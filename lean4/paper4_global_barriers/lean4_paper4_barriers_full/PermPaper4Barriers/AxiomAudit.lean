module

import Lean
meta import Lean.Replay
meta import Lean.Util.CollectAxioms
import all Lean.Util.CollectAxioms

open Lean

/- Load the private parts, reconstruct the dependency base, replay and traverse bodies.
This file is an IO command, with no declarations added to the mathematical library. -/
#eval show IO Unit from do
  let root := `PermPaper4Barriers
  let env ← importModules #[{module := root}] {} (level := .private)
  let mut baseImports : Array Import := #[]
  let mut todo : Std.HashMap Name ConstantInfo := {}
  let mut seen := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if root.isPrefixOf mod then
      seen := seen + 1
      IO.println s!"module|{mod}|{data.constNames.size}"
      for dep in data.imports do
        if !root.isPrefixOf dep.module then
          baseImports := baseImports.push dep
      for n in data.constNames do
        let some ci := env.toKernelEnv.find? n | throw (IO.userError s!"missing {n}")
        if ci.isUnsafe || ci.isPartial || ci.isAxiom then
          throw (IO.userError s!"rejected {n}")
        if todo.contains n then throw (IO.userError s!"duplicate declaration {n}")
        todo := todo.insert n ci
  unless seen == 51 && todo.size > 0 do throw (IO.userError s!"bad coverage {seen}")
  let base ← importModules baseImports {} (level := .private)
  for n in todo.keys do
    if (base.toKernelEnv.find? n).isSome then throw (IO.userError s!"overlap {n}")
  let checked ← base.toKernelEnv.replay todo
  let names := todo.keysArray.qsort Name.lt
  let lists := CollectAxioms.runM env do
    names.mapM (CollectAxioms.collectAndGet (fun _ _ => none))
  unless names.size == lists.size do throw (IO.userError "incomplete dependency audit")
  for n in names, deps in lists do
    let some ci := checked.find? n | throw (IO.userError s!"omitted {n}")
    unless deps.all (fun d => #[`propext, `Classical.choice, `Quot.sound].contains d) do
      throw (IO.userError s!"forbidden dependency {n} {deps}")
    let kind := if ci.isTheorem then "thm" else "decl"
    IO.println s!"checked|{kind}|{n}|{String.intercalate "," (deps.toList.map toString)}"
  IO.println s!"modules={seen} replay={names.size} verified={lists.size}"
