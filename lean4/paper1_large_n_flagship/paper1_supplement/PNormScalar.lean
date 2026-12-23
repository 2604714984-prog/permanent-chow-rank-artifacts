import PLogMajor
import Mathlib.Analysis.MeanInequalities

/-! Finite normalized scalar Lp estimates for Appendix B. -/
noncomputable section
namespace Paper1.Schatten
open Finset

def lp (d : ℕ) (p : ℝ) (a : ℕ → ℝ) : ℝ :=
  ((∑ i ∈ Finset.range d, a i ^ p) / (d : ℝ)) ^ (1 / p)

variable {d : ℕ} {a b : ℕ → ℝ} {p q r c : ℝ}

private theorem sum_nn (d : ℕ) (p : ℝ) (ha : ∀ i, 0 ≤ a i) :
    0 ≤ ∑ i ∈ range d, a i ^ p :=
  sum_nonneg (fun i _ => Real.rpow_nonneg (ha i) p)

private theorem normalize (d : ℕ) (p : ℝ) (ha : ∀ i, 0 ≤ a i) :
    lp d p a = (∑ i ∈ range d, a i ^ p) ^ (1 / p) / (d : ℝ) ^ (1 / p) :=
  Real.div_rpow (sum_nn d p ha) (Nat.cast_nonneg d) _

theorem lp_mono (ha : ∀ i, 0 ≤ a i) (hp : 0 < p)
    (h : ∑ i ∈ range d, a i ^ p ≤ ∑ i ∈ range d, b i ^ p) : lp d p a ≤ lp d p b :=
  Real.rpow_le_rpow (div_nonneg (sum_nn d p ha) (Nat.cast_nonneg d))
    (div_le_div_of_nonneg_right h (Nat.cast_nonneg d)) (one_div_pos.mpr hp).le

theorem lp_product (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (he : 1 / p + 1 / q = 1 / r) :
    lp d r (fun i => a i * b i) ≤ lp d p a * lp d q b := by
  have hp0 := lt_of_lt_of_le zero_lt_one hp
  have hq0 := lt_of_lt_of_le zero_lt_one hq
  have hr0 := lt_of_lt_of_le zero_lt_one hr
  have ht : Real.HolderTriple p q r :=
    ⟨by simpa only [one_div] using he, hp0, hq0⟩
  have hab (i : ℕ) := mul_nonneg (ha i) (hb i)
  have hs := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg (range d) ht
    (f := a) (g := b) (fun i _ => ha i) (fun i _ => hb i)
  have h := Real.rpow_le_rpow (sum_nn d r hab) hs (one_div_pos.mpr hr0).le
  have cancel (t : ℝ) : r / t * (1 / r) = 1 / t := by
    rw [div_mul_eq_mul_div, one_div r, mul_inv_cancel₀ hr0.ne']
  rw [Real.mul_rpow (Real.rpow_nonneg (sum_nn d p ha) _) (Real.rpow_nonneg (sum_nn d q hb) _),
    ← Real.rpow_mul (sum_nn d p ha), ← Real.rpow_mul (sum_nn d q hb), cancel, cancel] at h
  rw [normalize d r hab, normalize d p ha, normalize d q hb, div_mul_div_comm,
    ← Real.rpow_add_of_nonneg (Nat.cast_nonneg d) (one_div_pos.mpr hp0).le
      (one_div_pos.mpr hq0).le, he]
  exact div_le_div_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg d) _)

theorem lp_sum (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hp : 1 ≤ p) :
    lp d p (fun i => a i + b i) ≤ lp d p a + lp d p b := by
  have h := Real.Lp_add_le_of_nonneg (range d) hp
    (f := a) (g := b) (fun i _ => ha i) (fun i _ => hb i)
  rw [normalize d p (fun i => add_nonneg (ha i) (hb i)), normalize d p ha,
    normalize d p hb, ← add_div]
  exact div_le_div_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg d) _)

theorem lp_scale_pos (ha : ∀ i, 0 ≤ a i) (hp : 0 < p) (hc : 0 ≤ c) :
    lp d p (fun i => c * a i) = c * lp d p a := by
  have h : ∑ i ∈ range d, (c * a i) ^ p = c ^ p * ∑ i ∈ range d, a i ^ p := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => Real.mul_rpow hc (ha i))
  unfold lp
  rw [h, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hc p)
    (div_nonneg (sum_nn d p ha) (Nat.cast_nonneg d)), one_div, Real.rpow_rpow_inv hc hp.ne']

theorem lp_scale (ha : ∀ i, 0 ≤ a i) (hp : 1 ≤ p) (hc : 0 ≤ c) :
    lp d p (fun i => c * a i) = c * lp d p a :=
  lp_scale_pos ha (lt_of_lt_of_le zero_lt_one hp) hc

end Paper1.Schatten
