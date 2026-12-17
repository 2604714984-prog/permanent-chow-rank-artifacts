module
public import PermR107Core.Tangent

@[expose] public section
noncomputable section
namespace PermR107Core
open Finset

def D4 (a r : ℝ) := a + Real.sqrt (a ^ 2 + (8 * a - 1 / 2) * r) + 4 * r

theorem contact_constant {a b c : ℝ} (hr : 0 ≤ a ^ 2 + 2 * a * b - c) :
    c = a * (2 * (a + Real.sqrt (a ^ 2 + 2 * a * b - c) + b)) -
      (a + Real.sqrt (a ^ 2 + 2 * a * b - c)) ^ 2 := by
  linarith only [Real.sq_sqrt hr]

/-- (107-1), keeping the intermediate quadratic expectation. -/
theorem safe_quadratic_truncation {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    {a b c v κ R : ℝ} (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (h1 : ∑ i, p i * x i = 0) (h2 : ∑ i, p i * x i ^ 2 = v)
    (h3 : ∑ i, p i * x i ^ 3 ≤ κ * v) (h4 : ∑ i, p i * x i ^ 4 - v ^ 2 ≤ R)
    (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 < a ^ 2 + 2 * a * b - c) :
    let u := a + Real.sqrt (a ^ 2 + 2 * a * b - c)
    let D := 2 * (u + b)
    a < u ∧ 0 < D ∧ c = a * D - u ^ 2 ∧
    ∑ i, p i * max (x i - a) 0 ^ 2 ≤
      (∑ i, p i * (x i ^ 2 + 2 * b * x i - c) ^ 2) / D ^ 2 ∧
    (∑ i, p i * (x i ^ 2 + 2 * b * x i - c) ^ 2) / D ^ 2 ≤
      (R + (v - c) ^ 2 + 4 * b ^ 2 * v + 4 * b * κ * v) / (4 * (u + b) ^ 2) := by
  intro u D
  have hu : a < u := lt_add_of_pos_right _ (Real.sqrt_pos.2 hr)
  have hd : 0 < D := by dsimp [D, u]; positivity
  have hc : c = a * D - u ^ 2 := contact_constant hr.le
  refine ⟨hu, hd, hc, tangent_expectation p x hp hd hc, ?_⟩
  rw [show D ^ 2 = 4 * (u + b) ^ 2 by unfold D; ring, quadratic_moments p x hm h1 h2]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [h4, mul_le_mul_of_nonneg_left h3 hb]

theorem safe_quadratic_four {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    {a v κ R : ℝ} (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (h1 : ∑ i, p i * x i = 0) (h2 : ∑ i, p i * x i ^ 2 = v)
    (h3 : ∑ i, p i * x i ^ 3 ≤ κ * v) (h4 : ∑ i, p i * x i ^ 4 - v ^ 2 ≤ R)
    (ha : 1 / 16 ≤ a) (hv : 0 ≤ v) :
    ∑ i, p i * max (x i - a) 0 ^ 2 ≤
      (R + v ^ 2 / 4 + 64 * v ^ 3 + 16 * κ * v ^ 2) / (4 * D4 a v ^ 2) := by
  have ha' : 0 < a := by linarith
  have he : a ^ 2 + 2 * a * (4 * v) - v / 2 = a ^ 2 + (8 * a - 1 / 2) * v := by ring
  have hr : 0 < a ^ 2 + 2 * a * (4 * v) - v / 2 := by
    rw [he]
    exact add_pos_of_pos_of_nonneg (pow_pos ha' _) (mul_nonneg (by linarith) hv)
  obtain ⟨_, _, _, h, h'⟩ := safe_quadratic_truncation p x hp hm h1 h2 h3 h4 ha'
    (show 0 ≤ 4 * v by positivity) hr
  refine (h.trans h').trans_eq ?_
  rw [he]
  unfold D4
  ring

/-- A comparison without differentiation. The two square-root factors are compared
by squaring, and the linear part uses 4√(rs) ≤ 4s. -/
theorem D4_ratio_mono {a r s : ℝ} (ha : 1 / 16 ≤ a)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : 4 * s < a) :
    r / D4 a r ^ 2 ≤ s / D4 a s ^ 2 := by
  have hs' := hr.trans hrs
  have ha' : 0 < a := by linarith
  have dr : 0 < D4 a r := by unfold D4; positivity
  have ds : 0 < D4 a s := by unfold D4; positivity
  rw [div_le_div_iff₀ (pow_pos dr 2) (pow_pos ds 2)]
  have ht := Real.sqrt_le_sqrt hrs
  have ht' : 4 * Real.sqrt r * Real.sqrt s ≤ a := by
    nlinarith only [mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg s),
      Real.sq_sqrt hs', hs]
  have hlin : Real.sqrt r * (a + 4 * s) ≤ Real.sqrt s * (a + 4 * r) := by
    linarith only [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 ht'),
      congrArg (· * Real.sqrt r) (Real.sq_sqrt hs'),
      congrArg (· * Real.sqrt s) (Real.sq_sqrt hr)]
  have hrad : Real.sqrt r * Real.sqrt (a ^ 2 + (8 * a - 1 / 2) * s) ≤
      Real.sqrt s * Real.sqrt (a ^ 2 + (8 * a - 1 / 2) * r) := by
    rw [← Real.sqrt_mul hr, ← Real.sqrt_mul hs']
    exact Real.sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_left hrs (sq_nonneg a)])
  have h : Real.sqrt r * D4 a s ≤ Real.sqrt s * D4 a r := by
    unfold D4
    linarith only [hlin, hrad]
  simpa only [mul_pow, Real.sq_sqrt hr, Real.sq_sqrt hs'] using
    pow_le_pow_left₀ (by positivity) h 2

def pricePolynomial {ι : Type*} [Fintype ι] (A : ι → ℝ) (i l : ι → ℕ) (w z : ℝ) :=
  ∑ j, A j * w ^ i j * z ^ l j

theorem full_quotient_monotonicity {ι : Type*} [Fintype ι]
    (A : ι → ℝ) (i l : ι → ℕ) (hA : ∀ j, 0 ≤ A j) (hl : ∀ j, 1 ≤ l j)
    {a w z w' z' : ℝ} (ha : 1 / 16 ≤ a) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hww : w ≤ w') (hzz : z ≤ z') (hbox : 4 * (w' * z') < a) :
    w * pricePolynomial A i l w z / D4 a (w * z) ^ 2 ≤
    w' * pricePolynomial A i l w' z' / D4 a (w' * z') ^ 2 := by
  have hw' := hw.trans hww
  have hz' := hz.trans hzz
  have hm := D4_ratio_mono ha (mul_nonneg hw hz) (mul_le_mul hww hzz hz hw') hbox
  unfold pricePolynomial
  rw [mul_sum, mul_sum, sum_div, sum_div]
  apply sum_le_sum
  intro j _
  have fact (x y : ℝ) :
      x * (A j * x ^ i j * y ^ l j) / D4 a (x * y) ^ 2 =
      A j * x ^ i j * y ^ (l j - 1) * (x * y / D4 a (x * y) ^ 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel (hl j), pow_succ]
    ring
  rw [fact, fact]
  have hAj := hA j
  exact mul_le_mul (by gcongr) hm (by positivity) (by positivity)

end PermR107Core
