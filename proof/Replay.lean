import Lean
import LeanChecker.Replay

/-!
Replay all safe entries from individual project objects into a fresh
Mathlib environment. Repeated generated theorem entries get separate
names, including copies hidden by the merged import environment.
-/
open Lean

abbrev ReverseEdges := Std.HashMap Name (List Name)

def children (c : ConstantInfo) : Array Name := Id.run do
  let mut ns := c.type.getUsedConstants
  if let some v := c.value? true then ns := ns ++ v.getUsedConstants
  if let .inductInfo k := c then ns := ns ++ k.ctors.toArray
  if let .recInfo r := c then
    for rule in r.rules do ns := ns ++ rule.rhs.getUsedConstants
  return ns

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def allowed : List Name := [`Classical.choice, `Quot.sound, `propext]

/-- Check every dependency including imported constants. Build reverse
edges once to report exact transitive axioms even across cycles. -/
def closure (env : Kernel.Environment) (roots : Array Name) : IO (Nat × ReverseEdges) := do
  let mut todo := roots
  let mut visited : Std.HashSet Name := {}
  let mut rev : ReverseEdges := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some c := env.find? n | throw <| IO.userError s!"missing dependency {n}"
    if c.isUnsafe || c.isPartial then throw <| IO.userError s!"unsafe dependency {n}"
    if c.isAxiom && !allowed.contains n then throw <| IO.userError s!"unapproved axiom {n}"
    for child in children c do
      rev := rev.insert child (n :: rev.getD child [])
      if !visited.contains child then todo := todo.push child
  return (visited.size, rev)

def ancestors (rev : ReverseEdges) (a : Name) : Std.HashSet Name := Id.run do
  let mut todo := #[a]
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    for p in rev.getD n [] do todo := todo.push p
  return seen

def controls (base : Environment) (job : System.FilePath) : IO Unit := do
  let bad := `RejectedTestTerm
  if base.contains bad then throw <| IO.userError "control name collision"
  let forged : ConstantInfo := .thmInfo {
    name := bad, levelParams := [], type := mkConst `False,
    value := mkConst `True.intro, all := [bad] }
  let rejected ← try
    let _ ← base.replay' (({} : Std.HashMap Name ConstantInfo).insert bad forged)
    pure false
  catch e =>
    IO.FS.writeFile (job / "control_type.log") e.toString
    pure true
  unless rejected do throw <| IO.userError "bad proof accepted"
  let forbidden ← try
    let _ ← closure base.toKernelEnv #[`sorryAx]
    pure false
  catch e =>
    IO.FS.writeFile (job / "control_axiom.log") e.toString
    pure true
  unless forbidden do throw <| IO.userError "forbidden axiom accepted"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected build directory"
  let job : System.FilePath := dir
  initSearchPath (← findSysroot)
  let roots := (← IO.FS.lines (job / "roots.txt")).map String.toName
  let expected := (← IO.FS.lines (job / "modules.txt")).map String.toName
  let lib := job / "lib"
  let objects := (← lib.readDir).filterMap fun f =>
    if f.path.extension == some "olean" then f.path.fileStem.map String.toName else none
  if objects.size != expected.size || !(expected.all objects.contains) then
    throw <| IO.userError "object set mismatch"
  for m in expected do
    let actual ← IO.FS.realPath (← findOLean m)
    if actual != (← IO.FS.realPath (lib / (m.toString ++ ".olean"))) then
      throw <| IO.userError s!"unexpected object path {m}"
  let base ← importModules #[{module := `Mathlib}] {} (trustLevel := 0)
  let src ← importModules (roots.map fun r => {module := r}) {} (trustLevel := 0)
  let upstream : Std.HashSet Name := Std.HashSet.ofArray base.header.moduleNames
  let extra := src.header.moduleNames.filter fun m => !upstream.contains m
  if extra.size != expected.size || !(expected.all extra.contains) then
    throw <| IO.userError s!"unexpected import closure {extra}"
  let mut batch : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut copies := 0
  let mut empty := 0
  let mut seen := 0
  let log ← IO.FS.Handle.mk (job / "objects.tsv") .write
  for m in src.header.moduleNames, md in src.header.moduleData do
    if !extra.contains m then continue
    if md.constNames != md.constants.map (·.name) then throw <| IO.userError s!"metadata {m}"
    if md.constants.isEmpty then empty := empty + 1
    for c in md.constants do
      seen := seen + 1
      let n := c.name
      let loc := (declRangeExt.find? (level := .exported) src n).orElse
        (fun _ => declRangeExt.find? (level := .server) src n)
      let line := (loc.map (·.selectionRange.pos.line)).getD 0
      if c.isAxiom then throw <| IO.userError s!"project axiom {n}"
      if (children c).contains `sorryAx then throw <| IO.userError s!"placeholder in {n}"
      if c.isUnsafe || c.isPartial then
        unless n.toString.endsWith "._unsafe_rec" do
          throw <| IO.userError s!"unexpected unsafe declaration {n}"
        skipped := skipped + 1
        log.putStrLn s!"{m}\tcompiler\t{n}\t{n}\t{kind c}\t{line}"
        continue
      if base.contains n then throw <| IO.userError s!"project declaration shadows Mathlib {n}"
      if let some old := batch[n]? then
        let .thmInfo t := c | throw <| IO.userError s!"repeated non-theorem {n}"
        let .thmInfo prev := old | throw <| IO.userError s!"shadowed non-theorem {n}"
        if t.type != prev.type || t.levelParams != prev.levelParams || t.value != prev.value then
          throw <| IO.userError s!"different duplicate proof {n}"
        let alias := Name.append (`CheckedCopies ++ m) n
        if base.contains alias || src.contains alias || batch.contains alias then
          throw <| IO.userError s!"alias conflict {alias}"
        batch := batch.insert alias (.thmInfo { t with name := alias, all := [alias] })
        copies := copies + 1
        log.putStrLn s!"{m}\tcopy\t{n}\t{alias}\t{kind c}\t0"
      else
        batch := batch.insert n c
        log.putStrLn s!"{m}\toriginal\t{n}\t{n}\t{kind c}\t{line}"
  log.flush
  if seen != batch.size + skipped then throw <| IO.userError "incomplete object batch"
  IO.println s!"objects\t{expected.size}\t{empty}\t{seen}\t{skipped}\t{copies}\t{batch.size}"
  (← IO.getStdout).flush
  let checked ← base.replay' batch
  let env := checked.toKernelEnv
  let edges ← IO.FS.Handle.mk (job / "edges.tsv") .write
  let bodies ← IO.FS.Handle.mk (job / "body-edges.tsv") .write
  for (n,c) in batch.toList do
    let some ci := env.find? n | throw <| IO.userError s!"not replayed {n}"
    if ci.type != c.type || ci.levelParams != c.levelParams || ci.value? true != c.value? true then
      throw <| IO.userError s!"changed declaration {n}"
    let ds := (children ci).toList.filter fun k => batch.contains k
    edges.putStrLn (String.intercalate "\t" (n.toString :: ds.map (·.toString)))
    -- New paths must be present in declaration values, independently of
    -- any reference that happens to occur only in the declaration type.
    let vs := match ci.value? true with
      | some v => v.getUsedConstants.toList.filter fun k => batch.contains k
      | none => []
    bodies.putStrLn (String.intercalate "\t" (n.toString :: vs.map (·.toString)))
  edges.flush
  bodies.flush
  let (count, rev) ← closure env (batch.toList.map Prod.fst).toArray
  let sets := allowed.map fun a => (a, ancestors rev a)
  let ax ← IO.FS.Handle.mk (job / "axioms.tsv") .write
  for (n,_) in batch.toList do
    let deps := sets.filterMap fun (a,ns) => if ns.contains n then some a.toString else none
    ax.putStrLn (String.intercalate "\t" (n.toString :: deps))
  ax.flush
  IO.println s!"closure\t{count}"
  controls base job
  IO.println "controls\t2"
  IO.println "PASS"
