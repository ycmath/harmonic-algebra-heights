# Prescribing principal ideal heights in harmonic algebras with the same Ehrhart and generator data

**[Won Chul Yang](https://orcid.org/0009-0004-6447-2688) · Independent Researcher · [Contact](mailto:wcy0969@gmail.com)**

The entire ordinary Ehrhart polynomial and all minimal generator multiplicities can agree while primes minimal over a single equation have different maximum heights. The paper identifies this excess in a class of harmonic algebras, prescribes finite quotients with a uniform grade shift and recovers the invariant from one dimension-dependent moment.

[Read the preprint](manuscript/Yang-Harmonic-Algebra-Heights-v0.1.pdf) · [Proof guide](GUIDE.md) · [All 25 mathematical statements](THEOREMS.md) · [Methods](METHODOLOGY.md)

## Run the checks

Extract the full software archive into a clean directory. With Python 3.10 or later and the standard library, run

```sh
python3 -IB verify.py
```

This reproduces the finite examples, compares the paper with the formal statement index and verifies the source manifest. For inventory alone, pass `--source-only`. A successful inventory or a GitHub Actions check does not establish the mathematical theorems.

## Rebuild the formal proof

See [the Lean project](proof/README.md) for the pinned upstream packages and alternate compiler locations. Use an installed Lean 4.28.0 with the Mathlib revision in [the manifest](proof/lake-manifest.json). The following command builds the 513 local modules in a new directory and replays the project declarations with the kernel.

```sh
OUT=$(mktemp -d)
PACKAGES=/path/to/.lake/packages
(cd proof && python3 -IB fresh.py --packages "$PACKAGES" --output "$OUT" --jobs 4)
```

The [entry file](proof/lean/HeightsMain.lean) lists 23 selected declarations. The checker replays the entire local project, including dependencies of the results not printed in the entry file. It checks 626 selected paths using proof values, with negative controls for ill-typed terms and undeclared axioms. It allows only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay verifies Lean statements. Their interpretation in the manuscript remains a separate mathematical responsibility.

## Files and versions

- [Preprint v0.1](manuscript/Heights.tex) has its own LaTeX sources and bibliography.
- [Software v0.1.0](CITATION.cff) includes the proofs, finite check programs and reference values. [Build and interpretation](VERIFICATION.md) describes their scope.
- The related paper, *Failure and persistence of graded Ehrhart reciprocity*, is a separate contribution. See Sections 1 and 12 of this manuscript. Each proof distribution contains all local dependencies. Keep the two Lean projects in separate search paths.
- [Licensing by material](RIGHTS.md) assigns CC BY 4.0 to the paper and scholarly records, and MITNC-1.0 to the source-available software and proof code.
