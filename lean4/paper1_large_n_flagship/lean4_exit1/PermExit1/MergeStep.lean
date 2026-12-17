module

public import PermExit1.MergeGrowth

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge
open PermExit1 Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n j : ℕ} {ι : Type v} [Fintype ι]


variable [CharZero K] (L : ι → Parent K n) (h : 2 ≤ n)
def side : PermExit1P3C.RootSide → RootSide
  | .inRoot => .inSide
  | .outRoot => .outSide

theorem sideDim (i : ι) (j : ℕ) (hj : j ≤ n) (ρ : PermExit1P3C.RootSide) :
    finrank K (root (L i) j hj (side ρ)) = (slots L h).rootDim i j ρ := by
  cases ρ <;> rfl

theorem step (W : PermExit1P3C.TWindowBounds n)
    (loc : PermExit1P3C.LocalNumericData actualPlan.{u}.c0 actualPlan.{u}.C_big actualPlan.{u}.remainder
      actualPlan.{u}.N0 n) (i : ι) (nz : ∀ t, L i t ≠ 0)
    (ns : ¬ PermExit1P3C.SmallClosedBand n (slots L h) i)
    (α : PermExit1P3C.ArmT) (ha : j ∈ PermExit1P3C.bandSources n α)
    (hj : j+2 ≤ n) (E : Finset ι) (a : PermExit1P3C.EvalFamily K n ι L h)
    (v : a.valid j) (w : a.valid (j+2)) (ρ : PermExit1P3C.RootSide) :
    ((n:ℝ)^(-(1:ℝ)/8) ≤ PermExit1P3C.entranceLoss n (slots L h) i →
      -big.{u}*Real.log n/n ≤ PermExit1P3C.liftedDelta (slots L h) a E i j hj ρ) ∧
    (PermExit1P3C.entranceLoss n (slots L h) i < (n:ℝ)^(-(1:ℝ)/8) →
      PermExit1P3C.muHat (PermExit1P3C.liftedDensity (slots L h) a E i j (by omega) ρ)/(2*(n:ℝ)^2) -
      PermExit1P3C.entranceLoss n (slots L h) i/(n:ℝ)^2 ≤ PermExit1P3C.liftedDelta (slots L h) a E i j hj ρ) := by
  have hj' : j ≤ n := by omega
  let Y := lift (L i) j hj' (side ρ) (Vij (family a) E i j hj')
  let Z := lift (L i) (j+2) hj (side ρ) (Nij (family a) E i (j+2) hj)
  have le : prodAt (J_i (L i) h) Y ≤ Z := Submodule.map₂_le.mpr
    (fun y hy x hx => multiplyLift_readings (family a) E i j hj' hj v w (side ρ) x hx y hy)
  have y : P2.density Y = PermExit1P3C.liftedDensity (slots L h) a E i j hj' ρ := by
    unfold P2.density P2.dim Y
    rw [preimageLift,sideDim L h,(inc_eq a E i j hj').1]; rfl
  have z : P2.density Z - P2.density Y = PermExit1P3C.liftedDelta (slots L h) a E i j hj ρ := by
    rw [y]
    unfold P2.density P2.dim Z
    rw [preimageLift,sideDim L h,(inc_eq a E i (j+2) hj).2]; rfl
  have hn : P2.Ground.start.{u} ≤ n := loc.large
  have win : P2.window n j := by
    unfold P2.window
    linarith [(bandSource W α ha).2.2.1]
  have fail := excludesTest W L h i nz hn ns hj win Y
  rw [← z,← y]
  constructor
  · intro _
    have e := (compare W L h i nz hn fail hj win Y).1.trans (densityMono le)
    rw [neg_mul,neg_div]
    linarith
  · intro sm
    exact (growth W L h i nz hn fail α ha Y sm).trans (sub_le_sub (densityMono le) le_rfl)

end Perm86.Merge
