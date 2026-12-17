module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PermR107Core
open Finset

/-- The constant term and the denominator must come from the same contact point. -/
theorem tangent_identity {a u b c : ℝ} (hc : c = a * (2 * (u + b)) - u ^ 2) (x : ℝ) :
    (x ^ 2 + 2 * b * x - c) - 2 * (u + b) * (x - a) = (x - u) ^ 2 := by
  rw [hc]
  ring

theorem tangent_majorant {a u b c x : ℝ} (hd : 0 < 2 * (u + b))
    (hc : c = a * (2 * (u + b)) - u ^ 2) :
    max (x - a) 0 ^ 2 ≤ (x ^ 2 + 2 * b * x - c) ^ 2 / (2 * (u + b)) ^ 2 := by
  rcases le_total (x - a) 0 with h|h
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [max_eq_left h, le_div_iff₀ (pow_pos hd 2), ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg h hd.le)
    (by linarith only [tangent_identity hc x, sq_nonneg (x - u)]) 2

variable {ι : Type*} [Fintype ι] (p x : ι → ℝ) {a u b c v κ R : ℝ}

theorem tangent_expectation (hp : ∀ i, 0 ≤ p i) (hd : 0 < 2 * (u + b))
    (hc : c = a * (2 * (u + b)) - u ^ 2) :
    ∑ i, p i * max (x i - a) 0 ^ 2 ≤
      (∑ i, p i * (x i ^ 2 + 2 * b * x i - c) ^ 2) / (2 * (u + b)) ^ 2 := by
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (tangent_majorant hd hc) (hp i)

theorem quadratic_moments (hm : ∑ i, p i = 1) (h1 : ∑ i, p i * x i = 0)
    (h2 : ∑ i, p i * x i ^ 2 = v) (b c : ℝ) :
    ∑ i, p i * (x i ^ 2 + 2 * b * x i - c) ^ 2 =
    (∑ i, p i * x i ^ 4) + 4 * b * (∑ i, p i * x i ^ 3) +
    (4 * b ^ 2 - 2 * c) * v + c ^ 2 := by
  have H (i : ι) : p i * (x i ^ 2 + 2 * b * x i - c) ^ 2 =
      p i * x i ^ 4 + 4 * b * (p i * x i ^ 3) +
      (4 * b ^ 2 - 2 * c) * (p i * x i ^ 2) + c ^ 2 * p i -
      4 * b * c * (p i * x i) := by ring
  simp_rw [H, sum_sub_distrib, sum_add_distrib, ← mul_sum, hm, h1, h2]
  ring

theorem tangent_bound (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (h1 : ∑ i, p i * x i = 0) (h2 : ∑ i, p i * x i ^ 2 = v)
    (h3 : ∑ i, p i * x i ^ 3 ≤ κ * v) (h4 : ∑ i, p i * x i ^ 4 - v ^ 2 ≤ R)
    (hb : 0 ≤ b) (hd : 0 < 2 * (u + b)) (hc : c = a * (2 * (u + b)) - u ^ 2) :
    ∑ i, p i * max (x i - a) 0 ^ 2 ≤
      (R + (v - c) ^ 2 + 4 * b ^ 2 * v + 4 * b * κ * v) / (2 * (u + b)) ^ 2 := by
  apply (tangent_expectation p x hp hd hc).trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [quadratic_moments p x hm h1 h2]
  linarith only [h4, mul_le_mul_of_nonneg_left h3 hb]

end PermR107Core
