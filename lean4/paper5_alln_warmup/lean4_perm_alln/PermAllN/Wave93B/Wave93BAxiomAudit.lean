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

import all PermAllN.Wave93B.Accounts
import all PermAllN.Wave93B.ActualIdeal
import all PermAllN.Wave93B.Average
import all PermAllN.Wave93B.Axes
import all PermAllN.Wave93B.Basics
import all PermAllN.Wave93B.Best554
import all PermAllN.Wave93B.Best644
import all PermAllN.Wave93B.Best650
import all PermAllN.Wave93B.Best740
import all PermAllN.Wave93B.Best830
import all PermAllN.Wave93B.Blocks
import all PermAllN.Wave93B.Boards
import all PermAllN.Wave93B.BoxLeading
import all PermAllN.Wave93B.Cascade
import all PermAllN.Wave93B.Cells
import all PermAllN.Wave93B.Centre
import all PermAllN.Wave93B.Clique
import all PermAllN.Wave93B.Compress
import all PermAllN.Wave93B.CostProjection
import all PermAllN.Wave93B.Cut1000
import all PermAllN.Wave93B.Cut555
import all PermAllN.Wave93B.Cut654
import all PermAllN.Wave93B.Cut660
import all PermAllN.Wave93B.Cut744
import all PermAllN.Wave93B.Cut750
import all PermAllN.Wave93B.Cut840
import all PermAllN.Wave93B.Cut930
import all PermAllN.Wave93B.Cuts
import all PermAllN.Wave93B.Delta
import all PermAllN.Wave93B.Device
import all PermAllN.Wave93B.Difference
import all PermAllN.Wave93B.DoubleKernel
import all PermAllN.Wave93B.DualBoards
import all PermAllN.Wave93B.Eleven
import all PermAllN.Wave93B.Enlarge
import all PermAllN.Wave93B.Even
import all PermAllN.Wave93B.EvenSuffix
import all PermAllN.Wave93B.Exterior
import all PermAllN.Wave93B.ExteriorPair
import all PermAllN.Wave93B.FiveCuts
import all PermAllN.Wave93B.Flow
import all PermAllN.Wave93B.Flow554
import all PermAllN.Wave93B.Flow644
import all PermAllN.Wave93B.Flow650
import all PermAllN.Wave93B.Flow740
import all PermAllN.Wave93B.Flow830
import all PermAllN.Wave93B.Flow900
import all PermAllN.Wave93B.Fractions
import all PermAllN.Wave93B.Free
import all PermAllN.Wave93B.FromTwelve
import all PermAllN.Wave93B.IdealAxes
import all PermAllN.Wave93B.Inside
import all PermAllN.Wave93B.Intertwine
import all PermAllN.Wave93B.KPlus
import all PermAllN.Wave93B.KPlusPrefix
import all PermAllN.Wave93B.LargeReserve
import all PermAllN.Wave93B.LastFlow
import all PermAllN.Wave93B.Limit
import all PermAllN.Wave93B.LinearRise
import all PermAllN.Wave93B.Linked
import all PermAllN.Wave93B.Low
import all PermAllN.Wave93B.Masks
import all PermAllN.Wave93B.Necessary
import all PermAllN.Wave93B.Nine
import all PermAllN.Wave93B.NonStar
import all PermAllN.Wave93B.Odd
import all PermAllN.Wave93B.OddSuffix
import all PermAllN.Wave93B.OneArrow
import all PermAllN.Wave93B.OneRigidity
import all PermAllN.Wave93B.PhysicalRank
import all PermAllN.Wave93B.PivotPlane
import all PermAllN.Wave93B.Plane
import all PermAllN.Wave93B.Potential
import all PermAllN.Wave93B.PowerCut
import all PermAllN.Wave93B.Pure
import all PermAllN.Wave93B.Quad
import all PermAllN.Wave93B.Ranks
import all PermAllN.Wave93B.Rates46
import all PermAllN.Wave93B.Rates47
import all PermAllN.Wave93B.Residual
import all PermAllN.Wave93B.Restriction
import all PermAllN.Wave93B.Route
import all PermAllN.Wave93B.Rows
import all PermAllN.Wave93B.SelectTwelve
import all PermAllN.Wave93B.Selection
import all PermAllN.Wave93B.Seven
import all PermAllN.Wave93B.Shapes
import all PermAllN.Wave93B.Slope554
import all PermAllN.Wave93B.Slope644
import all PermAllN.Wave93B.Slope650
import all PermAllN.Wave93B.Slope740
import all PermAllN.Wave93B.Slope830
import all PermAllN.Wave93B.Slope900
import all PermAllN.Wave93B.SmallBudget
import all PermAllN.Wave93B.SmallPools
import all PermAllN.Wave93B.SpanAxes
import all PermAllN.Wave93B.SparseBudget
import all PermAllN.Wave93B.SparseClosure
import all PermAllN.Wave93B.Stable
import all PermAllN.Wave93B.StarPoint
import all PermAllN.Wave93B.StarSets
import all PermAllN.Wave93B.Strong
import all PermAllN.Wave93B.SupportsTable
import all PermAllN.Wave93B.TagSupport
import all PermAllN.Wave93B.Tail23
import all PermAllN.Wave93B.Ten
import all PermAllN.Wave93B.TenFlow
import all PermAllN.Wave93B.TensorBound
import all PermAllN.Wave93B.Tiny
import all PermAllN.Wave93B.Tip
import all PermAllN.Wave93B.Transport
import all PermAllN.Wave93B.TwoPlane
import all PermAllN.Wave93B.Wall
import all PermAllN.Wave93B.WeakPair
import all PermAllN.Wave93B.WeakSlice
import all PermAllN.Wave93B.Weights
import all PermAllN.Wave93B.Words
import all PermAllN.Wave93B.Young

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
  unless count == 203 do throwError "Module census mismatch"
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

#check @PermAllN.Wave93B.stable_nonstar
#print axioms PermAllN.Wave93B.stable_nonstar
#check @PermAllN.Wave93B.classifyFive
#print axioms PermAllN.Wave93B.classifyFive
#check @PermAllN.Wave93B.five_growth
#print axioms PermAllN.Wave93B.five_growth
#check @PermAllN.Wave93B.low_growth
#print axioms PermAllN.Wave93B.low_growth
#check @PermAllN.Wave93B.low_joint
#print axioms PermAllN.Wave93B.low_joint
#check @PermAllN.Wave93B.grows_three
#print axioms PermAllN.Wave93B.grows_three
#check @PermAllN.Wave93B.low_four
#print axioms PermAllN.Wave93B.low_four
#check @PermAllN.Wave93B.low_three
#print axioms PermAllN.Wave93B.low_three
#check @PermAllN.Wave93B.twelve_reduced
#print axioms PermAllN.Wave93B.twelve_reduced
#check @PermAllN.Wave93B.Pencil_HighY_from_12
#print axioms PermAllN.Wave93B.Pencil_HighY_from_12
#check @PermAllN.Wave93B.polynomial_eight_from_12
#print axioms PermAllN.Wave93B.polynomial_eight_from_12
#check @PermAllN.Wave93B.graph46
#print axioms PermAllN.Wave93B.graph46
#check @PermAllN.Wave93B.rates46_proved
#print axioms PermAllN.Wave93B.rates46_proved
#check @PermAllN.Wave93B.graph47
#print axioms PermAllN.Wave93B.graph47
#check @PermAllN.Wave93B.prefix47
#print axioms PermAllN.Wave93B.prefix47
#check @PermAllN.Wave93B.cascade_bound
#print axioms PermAllN.Wave93B.cascade_bound
#check @PermAllN.Wave93B.power_two_axis
#print axioms PermAllN.Wave93B.power_two_axis
#check @PermAllN.Wave93B.board_cut
#print axioms PermAllN.Wave93B.board_cut
#check @PermAllN.Wave93B.chart_dim
#print axioms PermAllN.Wave93B.chart_dim
#check @PermAllN.Wave93B.restrict_lead
#print axioms PermAllN.Wave93B.restrict_lead
#check @PermAllN.Wave93B.descend_card
#print axioms PermAllN.Wave93B.descend_card
#check @PermAllN.Wave93B.tail_arm
#print axioms PermAllN.Wave93B.tail_arm
#check @PermAllN.Wave93B.pool
#print axioms PermAllN.Wave93B.pool
#check @PermAllN.Wave93B.floor_board
#print axioms PermAllN.Wave93B.floor_board
#check @PermAllN.Wave93B.floor_kept
#print axioms PermAllN.Wave93B.floor_kept
#check @PermAllN.Wave93B.bound_10_72_2
#print axioms PermAllN.Wave93B.bound_10_72_2
#check @PermAllN.Wave93B.bound_12_104_1
#print axioms PermAllN.Wave93B.bound_12_104_1
#check @PermAllN.Wave93B.selected3
#print axioms PermAllN.Wave93B.selected3
#check @PermAllN.Wave93B.power_small
#print axioms PermAllN.Wave93B.power_small
#check @PermAllN.Wave93B.floor_small
#print axioms PermAllN.Wave93B.floor_small
#check @PermAllN.Wave93B.bound_11_23_3
#print axioms PermAllN.Wave93B.bound_11_23_3
#check @PermAllN.Wave93B.bound_11_23_4
#print axioms PermAllN.Wave93B.bound_11_23_4
#check @PermAllN.Wave93B.limits23
#print axioms PermAllN.Wave93B.limits23
#check @PermAllN.Wave93B.two_subtotal
#print axioms PermAllN.Wave93B.two_subtotal
#check @PermAllN.Wave93B.selected4
#print axioms PermAllN.Wave93B.selected4
#check @PermAllN.Wave93B.limits394
#print axioms PermAllN.Wave93B.limits394
#check @PermAllN.Wave93B.cut394
#print axioms PermAllN.Wave93B.cut394
#check @PermAllN.Wave93B.cut328
#print axioms PermAllN.Wave93B.cut328
#check @PermAllN.Wave93B.Perm11_395_329_necessary
#print axioms PermAllN.Wave93B.Perm11_395_329_necessary
#check @PermAllN.Wave93B.rates58_regular
#print axioms PermAllN.Wave93B.rates58_regular
#check @PermAllN.Wave93B.cut23_split
#print axioms PermAllN.Wave93B.cut23_split
#check @PermAllN.Wave93B.Perm11_tail23
#print axioms PermAllN.Wave93B.Perm11_tail23
#check @PermAllN.Wave93B.Perm12_tail104_regular
#print axioms PermAllN.Wave93B.Perm12_tail104_regular
#check @PermAllN.Wave93B.Perm11_highY_split
#print axioms PermAllN.Wave93B.Perm11_highY_split
#check @PermAllN.Wave93B.Ferrers.floor126
#print axioms PermAllN.Wave93B.Ferrers.floor126
#check @PermAllN.Wave93B.bound125
#print axioms PermAllN.Wave93B.bound125
#check @PermAllN.Wave93B.limits_11_23
#print axioms PermAllN.Wave93B.limits_11_23
#check @PermAllN.Wave93B.Star.one_rigid
#print axioms PermAllN.Wave93B.Star.one_rigid
#check @PermAllN.Wave93B.Star.actual_cube
#print axioms PermAllN.Wave93B.Star.actual_cube
#check @PermAllN.Wave93B.Star.one_weak
#print axioms PermAllN.Wave93B.Star.one_weak
#check @PermAllN.Wave93B.odd11
#print axioms PermAllN.Wave93B.odd11
#check @PermAllN.Wave93B.odd12
#print axioms PermAllN.Wave93B.odd12
#check @PermAllN.Wave93B.rates58_proved
#print axioms PermAllN.Wave93B.rates58_proved
#check @PermAllN.Wave93B.Perm12_104
#print axioms PermAllN.Wave93B.Perm12_104
#check @PermAllN.Wave93B.Star.full_four
#print axioms PermAllN.Wave93B.Star.full_four
#check @PermAllN.Wave93B.Star.weak_pair
#print axioms PermAllN.Wave93B.Star.weak_pair
#check @PermAllN.Wave93B.Star.force_inside
#print axioms PermAllN.Wave93B.Star.force_inside
#check @PermAllN.Wave93B.Star.plane_of_square
#print axioms PermAllN.Wave93B.Star.plane_of_square
#check @PermAllN.Wave93B.Star.actual_four
#print axioms PermAllN.Wave93B.Star.actual_four
#check @PermAllN.Wave93B.Star.square_budget
#print axioms PermAllN.Wave93B.Star.square_budget
#check @PermAllN.Wave93B.Star.algebraic_budget
#print axioms PermAllN.Wave93B.Star.algebraic_budget
#check @PermAllN.Wave93B.Star.weak_slice
#print axioms PermAllN.Wave93B.Star.weak_slice
#check @PermAllN.Wave93B.even11
#print axioms PermAllN.Wave93B.even11
#check @PermAllN.Wave93B.rates47_proved
#print axioms PermAllN.Wave93B.rates47_proved
#check @PermAllN.Wave93B.Perm11_23
#print axioms PermAllN.Wave93B.Perm11_23
#check @PermAllN.Wave93B.Pencil_HighY_Closure_AllN
#print axioms PermAllN.Wave93B.Pencil_HighY_Closure_AllN
#check @PermAllN.Wave93B.polynomial_eight_from_11
#print axioms PermAllN.Wave93B.polynomial_eight_from_11
#check @PermAllN.Wave93B.first_shift
#print axioms PermAllN.Wave93B.first_shift
#check @PermAllN.Wave93B.first_missing
#print axioms PermAllN.Wave93B.first_missing
#check @PermAllN.Wave93B.four_flow
#print axioms PermAllN.Wave93B.four_flow
#check @PermAllN.Wave93B.graph38
#print axioms PermAllN.Wave93B.graph38
#check @PermAllN.Wave93B.rates38_proved
#print axioms PermAllN.Wave93B.rates38_proved
#check @PermAllN.Wave93B.Perm10_72
#print axioms PermAllN.Wave93B.Perm10_72
#check @PermAllN.Wave93B.four328
#print axioms PermAllN.Wave93B.four328
#check @PermAllN.Wave93B.limits328
#print axioms PermAllN.Wave93B.limits328
#check @PermAllN.Wave93B.Perm11_328
#print axioms PermAllN.Wave93B.Perm11_328
#check @PermAllN.Wave93B.Perm11_394
#print axioms PermAllN.Wave93B.Perm11_394
#check @PermAllN.Wave93B.Perm11_at_most_945
#print axioms PermAllN.Wave93B.Perm11_at_most_945
#check @PermAllN.Wave93B.Clifford.reserve_pos
#print axioms PermAllN.Wave93B.Clifford.reserve_pos
#check @PermAllN.Wave93B.Clifford.odd_suffix
#print axioms PermAllN.Wave93B.Clifford.odd_suffix
#check @PermAllN.Wave93B.Clifford.even_suffix
#print axioms PermAllN.Wave93B.Clifford.even_suffix
#check @PermAllN.Wave93B.Clifford.suffix_nonnegative
#print axioms PermAllN.Wave93B.Clifford.suffix_nonnegative
#check @PermAllN.Wave93B.Clifford.peaks
#print axioms PermAllN.Wave93B.Clifford.peaks
#check @PermAllN.Wave93B.Clifford.two_bounds
#print axioms PermAllN.Wave93B.Clifford.two_bounds
#check @PermAllN.Wave93B.Clifford.floor_rank
#print axioms PermAllN.Wave93B.Clifford.floor_rank
#check @PermAllN.Wave93B.Clifford.profile
#print axioms PermAllN.Wave93B.Clifford.profile
#check @PermAllN.Wave93B.Clifford.mask_ratio
#print axioms PermAllN.Wave93B.Clifford.mask_ratio
#check @PermAllN.Wave93B.Clifford.on_ideal
#print axioms PermAllN.Wave93B.Clifford.on_ideal
#check @PermAllN.Wave93B.Clifford.null_square
#print axioms PermAllN.Wave93B.Clifford.null_square
#check @PermAllN.Wave93B.Clifford_KPlus
#print axioms PermAllN.Wave93B.Clifford_KPlus
#check @PermAllN.Wave93B.Clifford.exterior_size
#print axioms PermAllN.Wave93B.Clifford.exterior_size
#check @PermAllN.Wave93B.Exterior_KPlus
#print axioms PermAllN.Wave93B.Exterior_KPlus
#check @PermAllN.Wave93B.Sparse.product_bound
#print axioms PermAllN.Wave93B.Sparse.product_bound
#check @PermAllN.Wave93B.Sparse.word_detect
#print axioms PermAllN.Wave93B.Sparse.word_detect
#check @PermAllN.Wave93B.Sparse.subprod_cap
#print axioms PermAllN.Wave93B.Sparse.subprod_cap
#check @PermAllN.Wave93B.Sparse.rise
#print axioms PermAllN.Wave93B.Sparse.rise
#check @PermAllN.Wave93B.Sparse.actual_ideal
#print axioms PermAllN.Wave93B.Sparse.actual_ideal
#check @PermAllN.Wave93B.Sparse.accounts
#print axioms PermAllN.Wave93B.Sparse.accounts
#check @PermAllN.Wave93B.Sparse.small10
#print axioms PermAllN.Wave93B.Sparse.small10
#check @PermAllN.Wave93B.Sparse.small11
#print axioms PermAllN.Wave93B.Sparse.small11
#check @PermAllN.Wave93B.Sparse.sparse_budget
#print axioms PermAllN.Wave93B.Sparse.sparse_budget
#check @PermAllN.Wave93B.Sparse.cost_projection
#print axioms PermAllN.Wave93B.Sparse.cost_projection
#check @PermAllN.Wave93B.Sparse.intertwines
#print axioms PermAllN.Wave93B.Sparse.intertwines
#check @PermAllN.Wave93B.Sparse.physical_eq
#print axioms PermAllN.Wave93B.Sparse.physical_eq
#check @PermAllN.Wave93B.Sparse.actual_rank
#print axioms PermAllN.Wave93B.Sparse.actual_rank
#check @PermAllN.Wave93B.Sparse.support_transfer
#print axioms PermAllN.Wave93B.Sparse.support_transfer
#check @PermAllN.Wave93B.Sparse.univ_kappa
#print axioms PermAllN.Wave93B.Sparse.univ_kappa
#check @PermAllN.Wave93B.JA93_S
#print axioms PermAllN.Wave93B.JA93_S
#check @PermAllN.Wave93B.JA93_S_prefix
#print axioms PermAllN.Wave93B.JA93_S_prefix
#check @PermAllN.Wave93B.JA93_S_AllN
#print axioms PermAllN.Wave93B.JA93_S_AllN
#check @PermAllN.Wave93B.polynomial_two_cells_from_10
#print axioms PermAllN.Wave93B.polynomial_two_cells_from_10
#check @PermAllN.Wave93B.Sparse.price_ideal
#print axioms PermAllN.Wave93B.Sparse.price_ideal
#check @PermAllN.Wave93B.Sparse.arm_actual
#print axioms PermAllN.Wave93B.Sparse.arm_actual
#check @PermAllN.Wave93B.Clifford_KPlus_prefix
#print axioms PermAllN.Wave93B.Clifford_KPlus_prefix
#check @PermAllN.Wave93B.Clifford_coverage
#print axioms PermAllN.Wave93B.Clifford_coverage
