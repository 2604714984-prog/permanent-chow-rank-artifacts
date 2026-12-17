module

public import PermExit1P2.TraceBudget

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

theorem rowBound {x y : ℝ} (nn : 1 ≤ n) (hx : 0 ≤ x) (hy : 0 < y) (u : y ≤ 1)
    (l : ℕ) (hl : 4 < l) (h : momentOrder n y ≤ l) :
    x^((1:ℝ)-1/(l:ℝ)) ≤ exp (3/2)*(x+y/(n:ℝ)^3) := by
  have p : (0:ℝ)<n := by exact_mod_cast nn
  have k : (1:ℝ)<l := by exact_mod_cast (show 1 < l by omega)
  let t := x+y/(n:ℝ)^3
  have a : 0 < t := by unfold t;positivity
  have b := Real.log_le_log (by positivity : 0 < y/(n:ℝ)^3)
    (show y/(n:ℝ)^3 ≤ t from le_add_of_nonneg_left hx)
  rw [Real.log_div hy.ne' (by positivity),Real.log_pow] at b
  have d : 2*log (n/y) ≤ (l:ℝ) := by
    unfold momentOrder at h
    exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by exact_mod_cast h)
  rw [Real.log_div p.ne' hy.ne'] at d
  have c : 0 ≤ 1-1/(l:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<l)).mpr k.le)
  apply le_trans (Real.rpow_le_rpow hx (show x ≤ t from le_add_of_nonneg_right (by positivity)) c)
  change t^((1:ℝ)-1/(l:ℝ)) ≤ exp (3/2)*t
  rw [Real.rpow_def_of_pos a]
  conv_rhs => rhs;rw [← Real.exp_log a]
  rw [← Real.exp_add,Real.exp_le_exp]
  rw [mul_sub,mul_one,mul_one_div]
  have l₀ : (0:ℝ) < l := by linarith
  have g : -log t/(l:ℝ) ≤ 3/2 :=
    (div_le_iff₀ l₀).mpr (by push_cast at b;linarith [Real.log_nonpos hy.le u])
  rw [neg_div] at g
  linarith
