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

import all PermAllN.Wave93.Arms
import all PermAllN.Wave93.Boundary
import all PermAllN.Wave93.CommonPencil
import all PermAllN.Wave93.Cost
import all PermAllN.Wave93.DoubleArrow
import all PermAllN.Wave93.DualMinimum
import all PermAllN.Wave93.EightClosure
import all PermAllN.Wave93.EightGrowth
import all PermAllN.Wave93.FlagBudget
import all PermAllN.Wave93.FullMult
import all PermAllN.Wave93.GK
import all PermAllN.Wave93.Growth
import all PermAllN.Wave93.HighYClosure
import all PermAllN.Wave93.IdealArrow
import all PermAllN.Wave93.IdealPower
import all PermAllN.Wave93.Intersection
import all PermAllN.Wave93.Leading
import all PermAllN.Wave93.Ledger
import all PermAllN.Wave93.LowShadow
import all PermAllN.Wave93.Matching
import all PermAllN.Wave93.MatchingCount
import all PermAllN.Wave93.MatchShadow
import all PermAllN.Wave93.MatrixTransfer
import all PermAllN.Wave93.MixBudget
import all PermAllN.Wave93.MixStep
import all PermAllN.Wave93.Obstruction
import all PermAllN.Wave93.ParentMult
import all PermAllN.Wave93.PencilLifting
import all PermAllN.Wave93.PencilRank
import all PermAllN.Wave93.Polarize
import all PermAllN.Wave93.PowerMean
import all PermAllN.Wave93.Prefix
import all PermAllN.Wave93.Radical
import all PermAllN.Wave93.Readout
import all PermAllN.Wave93.Separated
import all PermAllN.Wave93.Shadow
import all PermAllN.Wave93.SliceMult
import all PermAllN.Wave93.SmallDefect
import all PermAllN.Wave93.Switch
import all PermAllN.Wave93.TailCapacity
import all PermAllN.Wave93.TailOrtho
import all PermAllN.Wave93.TailPayment
import all PermAllN.Wave93.TailSelect
import all PermAllN.Wave93.Thin
import all PermAllN.Wave93.ThresholdCuts
import all PermAllN.Wave93.Thresholds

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
  unless count == 85 do throwError "Module census mismatch"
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

#check @PermAllN.Wave93.slice_sum
#print axioms PermAllN.Wave93.slice_sum
#check @PermAllN.Wave93.lift_slice
#print axioms PermAllN.Wave93.lift_slice
#check @PermAllN.Wave93.slice_increase
#print axioms PermAllN.Wave93.slice_increase
#check @PermAllN.Wave93.C1
#print axioms PermAllN.Wave93.C1
#check @PermAllN.Wave93.double_arrow
#print axioms PermAllN.Wave93.double_arrow
#check @PermAllN.Wave93.GP_plus
#print axioms PermAllN.Wave93.GP_plus
#check @PermAllN.Wave93.common_pencil
#print axioms PermAllN.Wave93.common_pencil
#check @PermAllN.Wave93.full_mult
#print axioms PermAllN.Wave93.full_mult
#check @PermAllN.Wave93.parent_full_mult
#print axioms PermAllN.Wave93.parent_full_mult
#check @PermAllN.Wave93.lead_product
#print axioms PermAllN.Wave93.lead_product
#check @PermAllN.Wave93.match_growth
#print axioms PermAllN.Wave93.match_growth
#check @PermAllN.Wave93.eight_steps
#print axioms PermAllN.Wave93.eight_steps
#check @PermAllN.Wave93.full_y_closure
#print axioms PermAllN.Wave93.full_y_closure
#check @PermAllN.Wave93.polynomial_full_y
#print axioms PermAllN.Wave93.polynomial_full_y
#check @PermAllN.Wave93.deficit_bound
#print axioms PermAllN.Wave93.deficit_bound
#check @PermAllN.Wave93.deficit_eight_fees
#print axioms PermAllN.Wave93.deficit_eight_fees
#check @PermAllN.Wave93.SmallDefect_AllN
#print axioms PermAllN.Wave93.SmallDefect_AllN
#check @PermAllN.Wave93.Pencil_HighY_from_1024
#print axioms PermAllN.Wave93.Pencil_HighY_from_1024
#check @PermAllN.Wave93.polynomial_eight
#print axioms PermAllN.Wave93.polynomial_eight
#check @PermAllN.Wave93.nonempty_prefix
#print axioms PermAllN.Wave93.nonempty_prefix
#check @PermAllN.Wave93.threshold38
#print axioms PermAllN.Wave93.threshold38
#check @PermAllN.Wave93.threshold47
#print axioms PermAllN.Wave93.threshold47
#check @PermAllN.Wave93.threshold46
#print axioms PermAllN.Wave93.threshold46
#check @PermAllN.Wave93.threshold58
#print axioms PermAllN.Wave93.threshold58
#check @PermAllN.Wave93.Perm10_cut_alternative
#print axioms PermAllN.Wave93.Perm10_cut_alternative
#check @PermAllN.Wave93.Perm11_cut_alternative
#print axioms PermAllN.Wave93.Perm11_cut_alternative
#check @PermAllN.Wave93.Perm11_cut_alternatives
#print axioms PermAllN.Wave93.Perm11_cut_alternatives
#check @PermAllN.Wave93.Perm12_cut_alternative
#print axioms PermAllN.Wave93.Perm12_cut_alternative
#check @PermAllN.Wave93.thin_pair
#print axioms PermAllN.Wave93.thin_pair
#check @PermAllN.Wave93.FullOrThin_AllN
#print axioms PermAllN.Wave93.FullOrThin_AllN
#check @PermAllN.Wave93.JA93_GK_AllN
#print axioms PermAllN.Wave93.JA93_GK_AllN
#check @PermAllN.Wave93.polynomial_GK
#print axioms PermAllN.Wave93.polynomial_GK
#check @PermAllN.Wave93.ideal_GP_plus
#print axioms PermAllN.Wave93.ideal_GP_plus
#check @PermAllN.Wave93.flag_budget
#print axioms PermAllN.Wave93.flag_budget
#check @PermAllN.Wave93.TrueTable_GP_plus
#print axioms PermAllN.Wave93.TrueTable_GP_plus
#check @PermAllN.Wave93.squareIdeal_pack
#print axioms PermAllN.Wave93.squareIdeal_pack
#check @PermAllN.Wave93.ideal_double_arrow
#print axioms PermAllN.Wave93.ideal_double_arrow
#check @PermAllN.Wave93.dual_injectivity
#print axioms PermAllN.Wave93.dual_injectivity
#check @PermAllN.Wave93.dual_minimum
#print axioms PermAllN.Wave93.dual_minimum
#check @PermAllN.Wave93.slice_full_mult
#print axioms PermAllN.Wave93.slice_full_mult
#check @PermAllN.Wave93.TrueTable_slice_full_mult
#print axioms PermAllN.Wave93.TrueTable_slice_full_mult
#check @PermAllN.Wave93.intersection_eq
#print axioms PermAllN.Wave93.intersection_eq
#check @PermAllN.Wave93.mat_preserves
#print axioms PermAllN.Wave93.mat_preserves
#check @PermAllN.Wave93.KStar_prefix
#print axioms PermAllN.Wave93.KStar_prefix
#check @PermAllN.Wave93.Pencil_short_localization
#print axioms PermAllN.Wave93.Pencil_short_localization
#check @PermAllN.Wave93.tail_cap
#print axioms PermAllN.Wave93.tail_cap
#check @PermAllN.Wave93.select_r
#print axioms PermAllN.Wave93.select_r
#check @PermAllN.Wave93.extension_arm
#print axioms PermAllN.Wave93.extension_arm
#check @PermAllN.Wave93.TrueTable_tail_capacity
#print axioms PermAllN.Wave93.TrueTable_tail_capacity
#check @PermAllN.Wave93.radical_test
#print axioms PermAllN.Wave93.radical_test
#check @PermAllN.Wave93.residual_dual
#print axioms PermAllN.Wave93.residual_dual
#check @PermAllN.Wave93.residual_complements
#print axioms PermAllN.Wave93.residual_complements
