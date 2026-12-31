#!/usr/bin/env python3
"""Offline check of the P10B v0.1 Lean source tree. No third-party Python packages."""
import argparse
import concurrent.futures as futures
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
VERSION = "4.28.0"
COMMIT = "7e01a1bf5c70fc6167d49c345d3bf80596e9a79b"
REPLAY_SHA = "e4d406f21f05f4baf97b8acca7f1dfca751f90d7fa9494828433ae8ac41ab2d1"
MODULE = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
IMPORT = re.compile(r"^\s*import\s+([\w.]+)\s*(?:--.*)?$")
BANNED = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|partial|run_cmd)\b|^#eval\b", re.M)
DECL = re.compile(r"\b(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque)\s+([\w'.₀-₉]+)")
START = re.compile(r"^\s*(?:@\[[^]]*\]\s*)?(?:(?:private|noncomputable|protected)\s+)*"
                   r"(?:theorem|lemma|def|abbrev|structure|inductive|opaque)\s+[\w'.₀-₉]+")
AX = re.compile(r"^'(.+?)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)$", re.M)


def require(ok, message):
    if not ok:
        raise RuntimeError(str(message))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    return digest(path.read_bytes())


def read(path):
    return json.loads(path.read_bytes())


def encode(obj):
    return (json.dumps(obj, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def save(path, obj):
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_bytes(encode(obj))
    tmp.replace(path)


def dependencies(text):
    imports = []
    require(not BANNED.search(text), "forbidden source token")
    for line in text.splitlines():
        if re.match(r"^\s*(?:public\s+|meta\s+)?import\b", line):
            match = IMPORT.fullmatch(line)
            require(match, "unsupported import: " + line)
            imports.append(match[1])
    return imports


def heights(graph):
    """Longest remaining path, also a cycle check."""
    todo = set(graph)
    children = {m: set() for m in graph}
    for m, parents in graph.items():
        for parent in parents:
            children[parent].add(m)
    level = {}
    while todo:
        ready = {m for m in todo if children[m] <= level.keys()}
        require(ready, ("cycle", sorted(todo)))
        for m in ready:
            level[m] = max([0] + [level[c] for c in children[m]]) + 1
        todo -= ready
    return level


def inspect_tree(base):
    cfg = read(base / "plan.json")
    require(cfg["schema"] == "CBS-CBJ/P10B/1", "wrong plan")
    require(sha(base/"Replay.lean")==REPLAY_SHA, "unexpected Lean replay checker")
    files = {p.relative_to(base).as_posix() for p in base.rglob("*")
             if p.is_file() and p.relative_to(base).parts[0] != ".lake"}
    signed = (base / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    manifest = {}
    for line in signed:
        checksum, name = line.split("  ", 1)
        require(name in files and name not in manifest and name != "SHA256SUMS", name)
        require(not (base / name).is_symlink() and sha(base / name) == checksum, "file hash " + name)
        manifest[name] = checksum
    require(set(manifest) == files - {"SHA256SUMS"}, "unlisted or missing files")
    meta = {"lean-toolchain", "lake-manifest.json", "lakefile.toml", "README.md",
            "Replay.lean", "fresh.py", "plan.json"}
    meta.add("proof-index.json")
    modules = cfg["modules"]
    require(set(manifest) == meta | {"lean/" + m + ".lean" for m in modules}, "payload mismatch")
    require((base / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
            "wrong Lean toolchain")
    packages = read(base / "lake-manifest.json")["packages"]
    require({p["name"]: p["rev"] for p in packages} == cfg["upstream"], "package revisions")
    graph = {}
    texts = {}
    for name, record in modules.items():
        require(MODULE.fullmatch(name), name)
        src = "lean/" + name + ".lean"
        require(record["source"] == src and manifest[src] == record["sha256"], src)
        txt = (base / src).read_text(encoding="utf-8")
        texts[name] = txt.splitlines()
        imports = dependencies(txt)
        require(imports == record["imports"], "imports " + name)
        for j in imports:
            require(j in modules or j == "Mathlib" or j.startswith("Mathlib."), (name, j))
        graph[name] = set(imports).intersection(modules)
    level = heights(graph)
    require(sorted(k for k in graph if level[k] == 1) == cfg["roots"], "incorrect import roots")
    check_index(read(base / "proof-index.json"), cfg, texts)
    return cfg, graph, level, texts


def checkout_revision(directory):
    """Read only the local package revision. This never contacts a remote."""
    gitdir = directory / ".git"
    if gitdir.is_file():
        pointer = gitdir.read_text().strip()
        require(pointer.startswith("gitdir: "), directory.name)
        gitdir = directory / pointer[8:]
    head = (gitdir / "HEAD").read_text().strip()
    if not head.startswith("ref: "):
        return head
    key = head[5:]
    common = gitdir / "commondir"
    shared = gitdir / common.read_text().strip() if common.exists() else gitdir
    for d in (gitdir, shared):
        if (d / key).is_file():
            return (d / key).read_text().strip()
        if (d / "packed-refs").is_file():
            for line in (d / "packed-refs").read_text().splitlines():
                if line.endswith(" " + key):
                    return line.split()[0]
    raise RuntimeError("cannot read local revision of " + directory.name)


def environment(cfg, packages, lean_arg, job):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_"))}
    env["LEAN_NUM_THREADS"] = "1"
    home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    lean = (lean_arg or home / "toolchains" / ("leanprover--lean4---v" + VERSION) / "bin/lean").resolve()
    require(lean.is_file(), "provide the installed compiler executable with --lean")
    # Replay calls Lean.findSysroot. Resolve its subprocess against the same
    # pinned compiler even in a non-login shell without an Elan shim.
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
    actual = subprocess.check_output([str(lean), "--version"], text=True, env=env, timeout=30).strip()
    require("version " + VERSION + "," in actual and COMMIT in actual, actual)
    libs = [job / "lib"]
    for name, rev in sorted(cfg["upstream"].items()):
        require(MODULE.fullmatch(name) and re.fullmatch(r"[0-9a-f]{40}", rev), name)
        directory = packages / name
        require(checkout_revision(directory) == rev, "upstream revision " + name)
        lib = directory / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    require((packages / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file(), "prebuild Mathlib")
    require(all(os.pathsep not in str(p) for p in libs), "unsupported search path delimiter")
    env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
    return env, str(lean), actual


def printed(text, lines, module):
    rows = AX.findall(text)
    ret = {}
    for name, ax in rows:
        deps = sorted(k.strip() for k in ax.split(",") if k.strip())
        require(set(deps) <= ALLOWED and ret.get(name, deps) == deps, (name, deps))
        ret[name] = deps
    requests = [r[1] for s in lines if (r := re.match(r"^\s*#print\s+axioms\s+([\w'.₀-₉]+)", s))]
    require(len(rows) >= len(requests), "missing axiom output " + module)
    for name in requests:
        require(any(k == name or k.endswith("." + name) for k in ret), (module, name))
    return ret


def edges_table(path):
    out = {}
    for s in path.read_text(encoding="utf-8").splitlines():
        n, *ds = s.split("\t")
        require(n and n not in out, "repeated kernel record " + n)
        out[n] = ds
    return out


def check_index(index, cfg, texts):
    require(index["source_sha256"] == {n: d["sha256"] for n, d in cfg["modules"].items()},
            "index source fingerprints")
    index_names = index["declarations"]
    located = set()
    for n, row in index_names.items():
        m, line = row["module"], row["line"]
        require(row["source"] == cfg["modules"][m]["source"], n)
        require(0 < line <= len(texts[m]), "invalid selection range " + n)
        match = DECL.search(texts[m][line - 1])
        require(match and n.endswith("." + match[2]) and row["kind"] == match[1], (n, line))
        require(set(row["axioms"]) <= ALLOWED, n)
        located.add((m, line))
    for m, lines in texts.items():
        for ln, s in enumerate(lines, 1):
            if START.match(s):
                require((m, ln) in located, ("source declaration not located", m, ln))
    for mod, entries in cfg["legacy_checks"].items():
        for n, ax in entries.items():
            require(index_names[n]["axioms"] == ax, (n, mod))
    for name in cfg["required_equivalences"]:
        require(index_names[name]["kind"] == "def", name)
    for name in cfg["required_theorems"]:
        require(index_names[name]["kind"] in ("lemma", "theorem"), name)
    require(index["checked_paths"] == cfg["paths"], "proof path inventory")
    require(index["body_paths"] == cfg["body_paths"] and all(
            cfg["paths"][n] == ds for n, ds in cfg["body_paths"].items()), "value-only paths")
    require(index["allowed_axioms"] == sorted(ALLOWED), "axiom policy")


def audit(job, cfg, texts, modules):
    out = (job / "replay.log").read_text(encoding="utf-8").splitlines()
    require(len(out) == 4 and out[-2:] == ["controls\t2", "PASS"], out[-8:])
    tag, *numbers = out[0].split("\t")
    require(tag == "objects" and out[1].startswith("closure\t"), out)
    count, pure, seen, skipped, copies, replayed = map(int, numbers)
    require(count == len(modules) and seen == skipped + replayed, "replay counts")
    require("type mismatch" in (job / "control_type.log").read_text(), "negative type control")
    require((job / "control_axiom.log").read_text() == "unapproved axiom sorryAx",
            "negative axiom control")
    graph, axioms = (edges_table(job / name) for name in ("edges.tsv", "axioms.tsv"))
    require(graph.keys() == axioms.keys() and len(graph) == replayed, "incomplete dependency data")
    require(all(set(ds) <= ALLOWED for ds in axioms.values()), "unapproved axiom")
    require(all(set(ds) <= graph.keys() for ds in graph.values()), "unknown graph vertex")
    bodies = edges_table(job / "body-edges.tsv")
    require(bodies.keys() == graph.keys() and all(set(ds) <= set(graph[n]) for n, ds in bodies.items()),
            "inconsistent declaration-value edges")
    imported, safe, excluded, aliases, decls = set(), set(), [], [], {}
    records = (job / "objects.tsv").read_text(encoding="utf-8").splitlines()
    require(len(records) == seen, "incorrect number of individual entries")
    for record in records:
        m, status, original, n, kind, ln = record.split("\t")
        require(m in modules, m)
        imported.add(m)
        if status == "compiler":
            require(n.endswith("._unsafe_rec") and n not in graph, n)
            excluded.append(n)
            continue
        require(n in graph and n not in safe, n)
        safe.add(n)
        if status == "copy":
            require(kind == "theorem" and original in graph and n.startswith("CheckedCopies."), n)
            require(axioms[n] == axioms[original], n)
            aliases.append(n)
            continue
        require(status == "original" and n == original, n)
        line = int(ln)
        if not line:
            continue
        match = DECL.search(texts[m][line - 1])
        if match and n.endswith("." + match[2]):
            decls[n] = dict(module=m, source=cfg["modules"][m]["source"], line=line,
                            kind=match[1], axioms=axioms[n])
    require(safe == graph.keys() and len(excluded) == skipped and len(aliases) == copies,
            "object inventory mismatch")
    require(len(modules) - len(imported) == pure, "empty module count")
    for module, info in modules.items():
        for name, ax in info["printed"].items():
            require(axioms.get(name) == ax, ("print vs replay", module, name, ax, axioms.get(name)))
    for module, entries in cfg["legacy_checks"].items():
        require(modules[module]["printed"] == entries, "original axiom inventory " + module)
    for kind, edges in (("paths", graph), ("body_paths", bodies)):
        for name, needs in cfg[kind].items():
            visited, todo = set(), [name]
            while todo:
                item = todo.pop()
                if item not in visited:
                    visited.add(item)
                    todo.extend(edges[item])
            missed = set(needs) - (visited - {name})
            require(not missed, ("missing proof dependencies", kind, name, missed))
    index = dict(source_sha256={n: d["sha256"] for n, d in cfg["modules"].items()},
                 declarations=decls, checked_paths=cfg["paths"], body_paths=cfg["body_paths"],
                 allowed_axioms=sorted(ALLOWED))
    check_index(index, cfg, texts)
    summary = dict(objects=seen, safe_replayed=replayed, safe_distinct=replayed-copies,
                   repeated_proofs_replayed=copies, compiler_only=sorted(excluded),
                   closure_including_upstream=int(out[1].split("\t")[1]),
                   modules_without_declarations=sorted(set(modules) - imported),
                   axiom_union=sorted(set().union(*map(set, axioms.values()))),
                   source_declarations=len(decls),
                   declarations_by_kind=dict(Counter(d["kind"] for d in decls.values())),
                   checked_paths=sum(map(len, cfg["paths"].values())),
                   body_paths=sum(map(len, cfg["body_paths"].values())),
                   negative_controls_rejected=["ill-typed proof", "forbidden axiom"],
                   new_axioms=0, placeholders=0, excluded_dependencies=0)
    return index, summary


def verify(base, packages, output, jobs, lean_arg=None):
    cfg, graph, level, texts = inspect_tree(base)
    output.mkdir(exist_ok=True, parents=True)
    job = Path(tempfile.mkdtemp(dir=output.resolve(), prefix="fresh-"))
    print(job, flush=True)
    (job / "lib").mkdir()
    (job / "log").mkdir()
    env, lean, actual = environment(cfg, packages.resolve(), lean_arg, job)
    require(1 <= jobs, "choose a positive compilation worker count")
    start = time.monotonic()
    done = {}
    pending = set(graph)
    result = dict(status="RUNNING", fresh=True, reused=0, workers=jobs,
                  verification="full clean source build and kernel replay",
                  toolchain=actual, upstream=cfg["upstream"], dry_run=cfg["dry_run"],
                  roots=cfg["roots"], sources=len(graph), modules=done, failures=[],
                  warning_count=0, manifest_sha256=sha(base / "SHA256SUMS"))

    def update():
        result.update(compiled=len(done), completed=len(done),
                      seconds=round(time.monotonic() - start, 2))
        save(job / "result.json", result)

    def build(m, parents):
        t = time.monotonic()
        path = cfg["modules"][m]["source"]
        obj, log = job / "lib" / (m + ".olean"), job / "log" / (m + ".log")
        require(not obj.exists() and not log.exists(), "unexpected object or log " + m)
        src_hash = sha(base / path)
        require(src_hash == cfg["modules"][m]["sha256"], path)
        command = [lean, "-s", "262144", "-DwarningAsError=true", "--root=lean", "-o", str(obj), path]
        with log.open("xb") as handle:
            run = subprocess.run(command, cwd=base, env=env, stdout=handle,
                                 stderr=subprocess.STDOUT)
        require(not run.returncode, (m, log.read_text(encoding="utf-8")[:2000]))
        text = log.read_text(encoding="utf-8")
        require(obj.is_file() and "sorryAx" not in text and
                "warning:" not in text and "error:" not in text, (m, text[:1800]))
        return dict(source=src_hash, object=sha(obj), log=sha(log), parents=parents,
                    built_from="source",
                    seconds=round(time.monotonic() - t, 2), printed=printed(text, texts[m], m))

    def unchanged():
        inspect_tree(base)
        require(result["manifest_sha256"] == sha(base / "SHA256SUMS"), "input changed")
        for m, row in done.items():
            require(sha(job / "lib" / (m + ".olean")) == row["object"], m)
            require(sha(job / "log" / (m + ".log")) == row["log"], m)
            require(row["parents"] == {p: done[p]["object"] for p in graph[m]}, m)

    update()
    try:
        tasks = {}
        with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            while pending or tasks:
                ready = sorted((m for m in pending if graph[m] <= done.keys()),
                               key=lambda m: (-level[m], m))
                for m in ready[:jobs-len(tasks)]:
                    pending.remove(m)
                    tasks[pool.submit(build, m, {p: done[p]["object"] for p in graph[m]})] = m
                require(tasks, "blocked dependency graph")
                for task in futures.wait(tasks, return_when=futures.FIRST_COMPLETED).done:
                    m = tasks.pop(task)
                    done[m] = task.result()
                    update()
                    print(f"{len(done)}/{len(graph)} {m} built {done[m]['seconds']}s", flush=True)
        unchanged()
        require(result["reused"] == 0 and result["compiled"] == len(graph), "wrong compilation scope")
        result["status"] = "COMPILED"
        update()
        for name, names in (("modules", sorted(graph)), ("roots", cfg["roots"])):
            (job / (name + ".txt")).write_text("\n".join(names) + "\n", encoding="utf-8")
        with (job / "replay.log").open("xb") as handle:
            run = subprocess.run([lean, "-s", "262144", "-DwarningAsError=true", "--run",
                                  "Replay.lean", str(job)], cwd=base, env=env, stdout=handle,
                                 stderr=subprocess.STDOUT)
        require(not run.returncode, (job / "replay.log").read_text()[-2000:])
        index, summary = audit(job, cfg, texts, done)
        save(job / "proof-index.json", index)
        require(index == read(base / "proof-index.json"), "replayed declarations changed")
        unchanged()
        evidence = ("modules.txt", "roots.txt", "replay.log", "control_type.log", "control_axiom.log",
                    "objects.tsv", "edges.tsv", "body-edges.tsv", "axioms.tsv", "proof-index.json")
        result.update(status="PASS", kernel=summary, hashes={k: sha(job / k) for k in evidence})
        print(f"PASS {result['compiled']} compiled, {result['reused']} reused, "
              f"{summary['safe_replayed']} replayed, "
              f"{summary['source_declarations']} source declarations", flush=True)
    except BaseException as exc:
        result["status"] = "FAIL"
        result["failures"].append(str(exc))
        raise
    finally:
        update()
    return job


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--inventory", action="store_true", help="hashes and source index only")
    p.add_argument("--packages", type=Path, help="local Lake packages directory")
    p.add_argument("--lean", type=Path, help="installed Lean compiler, not a downloader")
    p.add_argument("--output", type=Path, help="parent of a new build directory outside the source tree")
    p.add_argument("--jobs", type=int, default=3)
    args = p.parse_args()
    if args.inventory:
        cfg = inspect_tree(HERE)[0]
        print(f"Inventory OK for {len(cfg['modules'])} sources. No compilation or replay requested.")
        return
    if not args.packages or not args.output:
        p.error("--packages and --output are required for a fresh kernel run")
    require(not args.output.resolve().is_relative_to(HERE), "output must be outside the source tree")
    verify(HERE, args.packages, args.output, args.jobs, args.lean)


if __name__ == "__main__":
    main()
