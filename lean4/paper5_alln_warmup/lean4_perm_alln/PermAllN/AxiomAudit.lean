module

import Lean
meta import Lean.Replay
import all PermAllN
import all PermAllN.AppendixD
import all PermAllN.Boolean
import all PermAllN.Budget
import all PermAllN.Common
import all PermAllN.Corners
import all PermAllN.Differential
import all PermAllN.Essential
import all PermAllN.Extract
import all PermAllN.F0
import all PermAllN.Full
import all PermAllN.Generators
import all PermAllN.Grid
import all PermAllN.Groups
import all PermAllN.Initial
import all PermAllN.Joint
import all PermAllN.Minor
import all PermAllN.RealGrid
import all PermAllN.Transfer
import all PermAllN.Nullity
import all PermAllN.Open
import all PermAllN.Orbit
import all PermAllN.Pairing
import all PermAllN.Physical
import all PermAllN.Pivots
import all PermAllN.Products
import all PermAllN.ProductsSpan
import all PermAllN.Ratio
import all PermAllN.Scale
import all PermAllN.SharedCore
import all PermAllN.Six
import all PermAllN.Slots
import all PermAllN.Square
import all PermAllN.Squares
import all PermAllN.Statement
import all PermAllN.String
import all PermAllN.Target
import all PermAllN.Triangle
import all PermAllN.Values

open Lean

set_option maxHeartbeats 200000000 in
run_cmd do
  let env ← getEnv
  let project := fun (m : Name) => (`PermAllN).isPrefixOf m
  let mut entries : Std.HashMap Name ConstantInfo := {}
  let mut imports : Array Import := #[]
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if project mod then
      count := count + 1
      for imp in data.imports do
        unless project imp.module || imports.any (·.module == imp.module) do
          imports := imports.push { module := imp.module }
  let mut checkedDeps := 0
  for (name, ci) in env.constants.toList do
    let some id := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[id.toNat]!
    unless project mod do continue
    if let .axiomInfo _ := ci then throwError "Local postulate {name}"
    entries := entries.insert name ci
    let deps ← Lean.collectAxioms name
    for dep in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "公理越界 {name} {dep}"
    checkedDeps := checkedDeps + 1
  unless checkedDeps == entries.size && checkedDeps > 0 do throwError "Incomplete census"
  unless count == 39 do throwError "Module census mismatch"
  let base ← Lean.importModules imports {} 0 (level := .private)
  if base.header.moduleNames.any project then throwError "Local module in base"
  for n in entries.keys do
    if (base.find? n).isSome then throwError "Already present {n}"
  let checked ← Lean.Kernel.Environment.replay entries base.toKernelEnv
  for (n, ci) in entries do
    if ci.isUnsafe || ci.isPartial then throwError "Unreplayed helper {n}"
    let some actual := checked.find? n | throwError "Missing {n}"
    unless actual.type == ci.type && actual.levelParams == ci.levelParams do
      throwError "Changed {n}"
  IO.println s!"WHITELIST|{checkedDeps}|{entries.size}"
  IO.println s!"REPLAY|{count}|{entries.size}|0"

#check @PermAllN.ChowRank_ge_Dn
#print axioms PermAllN.ChowRank_ge_Dn
#check @PermAllN.Perm6_RankEq
#print axioms PermAllN.Perm6_RankEq
#check @PermAllN.polynomial_bound
#print axioms PermAllN.polynomial_bound
#check @PermAllN.ChowRank_ge_ratio
#print axioms PermAllN.ChowRank_ge_ratio
#print axioms PermAllN.common_certificate
#print axioms PermAllN.Dn_formula
#print axioms PermAllN.Six.delta_le
#print axioms PermAllN.Six.cubic_cap
#print axioms PermAllN.evaluation
#print axioms PermAllN.scaled_square

#print axioms PermAllN.Grid.real_box
#print axioms PermAllN.squares_minor
#print axioms PermAllN.squares_good_direct
