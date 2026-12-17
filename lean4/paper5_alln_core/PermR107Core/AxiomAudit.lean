module
import Lean
meta import Lean.Replay
meta import Lean.Util.CollectAxioms
import all Lean.Util.CollectAxioms

open Lean

/- This driver adds no mathematical declarations. Check that the umbrella
imports every library source, then reconstruct a fresh kernel importing
only its external dependencies. Include private constants and auxiliaries. -/
#eval show IO Unit from do
  let root := `PermR107Core
  let mut expected : Std.HashSet Name := {root}
  for f in ← (System.FilePath.mk "PermR107Core").readDir do
    if f.path.extension == some "lean" && f.fileName != "AxiomAudit.lean" then
      let some stem := f.path.fileStem | throw (IO.userError s!"bad path {f.path}")
      expected := expected.insert (root.str stem)
  let env ← importModules #[{module := root}] {} (level := .private)
  let mut baseImports : Array Import := #[]
  let mut todo : Std.HashMap Name ConstantInfo := {}
  let mut seen := 0
  let mut owners : Std.HashMap Name Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if root.isPrefixOf mod then
      unless expected.contains mod do throw (IO.userError s!"unexpected module {mod}")
      expected := expected.erase mod
      seen := seen + 1
      IO.println s!"module|{mod}|{data.constNames.size}"
      for dep in data.imports do
        if !root.isPrefixOf dep.module then
          baseImports := baseImports.push dep
      for n in data.constNames do
        let some ci := env.toKernelEnv.find? n | throw (IO.userError s!"missing {n}")
        if ci.isUnsafe || ci.isPartial || ci.isAxiom then
          throw (IO.userError s!"rejected {n}")
        if let some prev := owners[n]? then
          throw (IO.userError s!"duplicate {n} in {prev} and {mod}")
        todo := todo.insert n ci
        owners := owners.insert n mod
  unless expected.isEmpty && seen ≥ 5 && todo.size > 0 do
    throw (IO.userError s!"bad coverage {seen}, missing {expected.toList}")
  let base ← importModules baseImports {} (level := .private)
  for n in todo.keys do
    if (base.toKernelEnv.find? n).isSome then throw (IO.userError s!"overlap {n}")
  let checked ← base.toKernelEnv.replay todo
  let names := todo.keysArray.qsort Name.lt
  let lists := CollectAxioms.runM env do
    names.mapM (CollectAxioms.collectAndGet (fun _ _ => none))
  unless lists.size == names.size do throw (IO.userError "incomplete dependency traversal")
  let mut thms := 0
  for n in names, deps in lists do
    let some ci := checked.find? n | throw (IO.userError s!"omitted {n}")
    unless deps.all (fun d => #[`propext, `Classical.choice, `Quot.sound].contains d) do
      throw (IO.userError s!"forbidden dependency {n} {deps}")
    if ci.isTheorem then thms := thms + 1
    let kind := if ci.isTheorem then "thm" else "decl"
    IO.println s!"checked|{kind}|{n}|{String.intercalate "," (deps.toList.map toString)}|{owners[n]!}"
  IO.println s!"modules={seen} replay={names.size} verified={lists.size} kernel_theorems={thms}"
