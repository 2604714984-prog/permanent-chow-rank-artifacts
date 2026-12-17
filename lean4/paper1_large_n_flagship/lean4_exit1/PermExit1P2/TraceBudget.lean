module

public import PermExit1P2.HighInput

@[expose] public section
noncomputable section
namespace Perm86.P2.Link
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Tall Initial Filter
open scoped Topology

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {p : NumericPlan src}

set_option maxHeartbeats 500000 in
theorem tinyShift (B : StrictMax A) {x : ℝ} (sample : SampleScale n x)
    (cols : ColumnLaws I L) (a : HighScale src n b sam d) (fit : usable a) :
    shift L b sam ≤ density B.Y.Y/n := by
  have h := minSample fit.1
  have t := (a.room A.s A.valid.2).1
  have e := a.degree
  have v : (b:ℝ) ≤ n := by exact_mod_cast (show b ≤ n by omega)
  have u : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have l : (n:ℝ) ≤ (n:ℝ)^96 := le_self_pow₀ u (by norm_num)
  have k : (2*(b:ℝ)+5)*32*2 ≤ sam^2*(n:ℝ)^98 := by
    have y : (100:ℝ)^2 ≤ (sam*n)^2 := pow_le_pow_left₀ (by norm_num) h _
    have q := mul_le_mul y l (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg _)
    linarith only [q,v,u]
  have g : w₀ L sam ≤ 2*density B.Y.Y*(n:ℝ)^(-98:ℤ) :=
    (fixedFromHeads sample cols B.small).1.trans B.tinyStart.2.2
  have hn : 0 < (n:ℝ) := by linarith
  have hs := Tiny.rate.1
  unfold shift costUnit
  refine le_trans (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤
    (2*(b:ℝ)+5)*(32/(sam^2*n)))) ?_
  rw [show (n:ℝ)^(-98:ℤ) = ((n:ℝ)^98)⁻¹ by rw [zpow_neg,zpow_ofNat]]
  have a₀ := mul_le_mul_of_nonneg_right k B.tinyStart.1.le
  field_simp
  linarith only [a₀]

omit [CharZero K] in
theorem coarseShift {x : ℝ} (sample : SampleScale n x) (fail : ¬Test2 L) :
    shift L 3 (1/32) ≤ 75694080*log n/n := by
  have h : w₀ L (1/32) ≤ 210*log n := by
    rw [w₀,floorCoarse]
    exact (coarseFailure sample L fail).2
  unfold shift costUnit
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ (2*(↑(3:ℕ):ℝ)+5)*(32/((1/32)^2*n)))).trans_eq ?_
  push_cast
  ring
