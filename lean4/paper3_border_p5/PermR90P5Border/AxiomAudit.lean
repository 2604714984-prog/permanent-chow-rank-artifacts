module

import Lean
meta import Lean.Replay
meta import Lean.Util.CollectAxioms
import all Lean.Util.CollectAxioms

open Lean

/- Load the private parts, reconstruct the dependency base, replay and traverse bodies.
This file is an IO command, with no declarations added to the mathematical library. -/
#eval show IO Unit from do
  let root := `PermR90P5Border
  -- Enumerate all project modules explicitly, including the aggregate import.
  -- The IO driver here does not contribute declarations to that library.
  let expected : Array Name := #[
    `PermR90P5Border,
    `PermR90P5Border.AllNBorderAndLifting,
    `PermR90P5Border.AllNTangentRigidity,
    `PermR90P5Border.Artinian60gt50,
    `PermR90P5Border.AxisBlock,
    `PermR90P5Border.AxisConstants,
    `PermR90P5Border.AxisCubic,
    `PermR90P5Border.AxisDescent,
    `PermR90P5Border.AxisEquality,
    `PermR90P5Border.AxisLeak,
    `PermR90P5Border.AxisOrder,
    `PermR90P5Border.AxisRepeat,
    `PermR90P5Border.AxisTwist,
    `PermR90P5Border.Band,
    `PermR90P5Border.Batch,
    `PermR90P5Border.BoardShadow,
    `PermR90P5Border.ChosenArc,
    `PermR90P5Border.ChosenAxis,
    `PermR90P5Border.Classify,
    `PermR90P5Border.ComplementaryArcAnd14,
    `PermR90P5Border.CubicGrid,
    `PermR90P5Border.CubicSaturation,
    `PermR90P5Border.GenericRanks,
    `PermR90P5Border.GraphDifference,
    `PermR90P5Border.GraphLift,
    `PermR90P5Border.GraphOrder,
    `PermR90P5Border.GraphSymmetry,
    `PermR90P5Border.GridDifferential,
    `PermR90P5Border.GridShadow,
    `PermR90P5Border.MixedRank,
    `PermR90P5Border.MixedUniform,
    `PermR90P5Border.OrderGrading,
    `PermR90P5Border.OrderLocal,
    `PermR90P5Border.OrderNil,
    `PermR90P5Border.OrderRestriction,
    `PermR90P5Border.PlaneGraph,
    `PermR90P5Border.Polar,
    `PermR90P5Border.Pullback,
    `PermR90P5Border.QuadraticPull,
    `PermR90P5Border.QuadTwist,
    `PermR90P5Border.SquareZero,
    `PermR90P5Border.TableTwist,
    `PermR90P5Border.TenSieve,
    `PermR90P5Border.TorusLimit,
    `PermR90P5Border.TwoPlane,
    `PermR90P5Border.UnconditionalP5,
    `PermR90P5Border.ValuationArc,
    `PermR90P5Border.ValuationLattice]
  let required : Array Name := #[
    `PermR90P5Border.Rank.not_border_fifteen,
    `PermR90P5Border.Rank.border_implies_hasArc,
    `PermR90P5Border.Rank.p5_border_unconditional,
    `PermR90P5Border.Rank.p5_border_fields]
  let env ← importModules #[{module := root}] {} (level := .private)
  let mut baseImports : Array Import := #[]
  let mut todo : Std.HashMap Name ConstantInfo := {}
  let mut seen := 0
  let mut origins : Std.HashMap Name Name := {}
  let mut records := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if root.isPrefixOf mod then
      unless expected.contains mod do throw (IO.userError s!"unlisted module {mod}")
      IO.println s!"loaded|{mod}|{data.constNames.size}"
      seen := seen + 1
      for dep in data.imports do
        if !root.isPrefixOf dep.module then
          baseImports := baseImports.push dep
      unless data.constNames.size == data.constants.size do
        throw (IO.userError s!"malformed module {mod}")
      for n in data.constNames, raw in data.constants do
        records := records + 1
        let some ci := env.toKernelEnv.find? n | throw (IO.userError s!"missing {n}")
        if raw.name != n || raw != ci then
          throw (IO.userError s!"nonidentical declaration {mod} {n}")
        if let some prev := origins[n]? then
          IO.println s!"identical|{n}|{prev}|{mod}"
        else
          origins := origins.insert n mod
        if ci.isUnsafe || ci.isPartial || ci.isAxiom then
          throw (IO.userError s!"rejected {n}")
        todo := todo.insert n ci
  for mod in expected do
    unless env.header.moduleNames.contains mod do throw (IO.userError s!"missing module {mod}")
  unless seen == expected.size && todo.size > 0 do throw (IO.userError s!"bad coverage {seen}")
  for n in required do
    let some ci := todo[n]? | throw (IO.userError s!"absent result {n}")
    unless ci.isTheorem do throw (IO.userError s!"expected a theorem {n}")
  IO.println s!"records={records} distinct={todo.size} identical={records - todo.size}"
  let base ← importModules baseImports {} (level := .private)
  for n in todo.keys do
    if (base.toKernelEnv.find? n).isSome then throw (IO.userError s!"overlap {n}")
  let checked ← base.toKernelEnv.replay todo
  let names := todo.keysArray.qsort Name.lt
  let lists := CollectAxioms.runM env do
    names.mapM (CollectAxioms.collectAndGet (fun _ _ => none))
  for n in names, deps in lists do
    let some ci := checked.find? n | throw (IO.userError s!"omitted {n}")
    unless deps.all (fun d => #[`propext, `Classical.choice, `Quot.sound].contains d) do
      throw (IO.userError s!"forbidden dependency {n} {deps}")
    let kind := if ci.isTheorem then "thm" else "decl"
    IO.println s!"checked|{kind}|{n}|{String.intercalate "," (deps.toList.map toString)}"
  unless lists.size == names.size do throw (IO.userError "incomplete dependency traversal")
  IO.println s!"modules={seen} replay={names.size} verified={lists.size}"


