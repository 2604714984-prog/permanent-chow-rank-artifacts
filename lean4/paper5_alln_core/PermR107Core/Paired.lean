module
public import PermR107Core.Tangent

@[expose] public section
noncomputable section
namespace PermR107Core
open Finset

def L11 (r : ℝ) := 1 + r / (2 + r)
def L12 (r : ℝ) := (1 + r) / (2 + r)
def L22 (r : ℝ) := 1 + 1 / (r * (2 + r))
def slope (r : ℝ) := r / (1 + r)
def dualNormSq (r x y : ℝ) := (x - slope r * y) ^ 2 + y ^ 2 / L22 r
def pairNormSq (r u v : ℝ) := L11 r * u ^ 2 + 2 * L12 r * u * v + L22 r * v ^ 2

theorem L22_ge_one {r : ℝ} (hr : 0 < r) : 1 ≤ L22 r := by
  unfold L22
  exact le_add_of_nonneg_right (by positivity)

theorem pair_factor {r : ℝ} (hr : 0 < r) (u v : ℝ) :
    pairNormSq r u v = u ^ 2 + L22 r * (v + slope r * u) ^ 2 := by
  unfold pairNormSq L11 L12 L22 slope
  field_simp
  ring

theorem dual_factor {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    dualNormSq r x y = x ^ 2 + 2 * slope r * y * (y - x) := by
  have he : 1 / L22 r = 2 * slope r - slope r ^ 2 := by
    unfold L22 slope
    field_simp
    ring
  unfold dualNormSq
  rw [show y ^ 2 / L22 r = y ^ 2 * (1 / L22 r) by ring, he]
  ring

theorem unit_square_dual {r x y : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    dualNormSq r x y ≤ 1 := by
  have ht : 0 ≤ slope r := by unfold slope; positivity
  have ht' : 0 ≤ 1 - 2 * slope r := by
    unfold slope
    field_simp
    linarith
  rcases hx with ⟨hx,hx'⟩
  rcases hy with ⟨hy,hy'⟩
  rw [dual_factor hr]
  have hty : 2 * slope r * y ≤ 1 := by nlinarith
  have hxy := mul_le_mul_of_nonneg_left (show y - x ≤ 1 - x by linarith)
    (show 0 ≤ 2 * slope r * y by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hty (sub_nonneg.mpr hx')]

theorem pair_cauchy {r : ℝ} (hr : 0 < r) (x y u v : ℝ) :
    (x * u + y * v) ^ 2 ≤ dualNormSq r x y * pairNormSq r u v := by
  have hl : 0 < L22 r := lt_of_lt_of_le zero_lt_one (L22_ge_one hr)
  rw [pair_factor hr]
  unfold dualNormSq
  field_simp
  linarith only [sq_nonneg (L22 r * (x - slope r * y) * (v + slope r * u) - y * u)]

/-- Quadratic-form definition of vvᵀ ⪯ L on the entire unit square. -/
theorem paired_psd {r x y : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (u v : ℝ) :
    (x * u + y * v) ^ 2 ≤ L11 r * u ^ 2 + 2 * L12 r * u * v + L22 r * v ^ 2 := by
  apply (pair_cauchy hr x y u v).trans
  have h : 0 ≤ pairNormSq r u v := by
    rw [pair_factor hr]
    have hl := L22_ge_one hr
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_right (unit_square_dual hr hr' hx hy) h).trans_eq (one_mul _)

/-- Center along the scalar identity vector e of unit Hilbert-Schmidt norm.
Real coordinates may include both the real and imaginary parts. -/
theorem centered_norm_reduction {ι : Type*} [Fintype ι] (e x z : ι → ℝ)
    {r m y : ℝ} (he : ∑ i, e i ^ 2 = 1)
    (hm : ∑ i, e i * x i = m) (hy : ∑ i, e i * z i = y)
    (h : ∑ i, dualNormSq r (x i) (z i) ≤ y) :
    ∑ i, dualNormSq r (x i - m * e i) (z i - y * e i) ≤ y - y ^ 2 / L22 r := by
  have H (i : ι) : dualNormSq r (x i - m * e i) (z i - y * e i) =
      dualNormSq r (x i) (z i) + dualNormSq r m y * e i ^ 2 -
      2 * (m - slope r * y) * (e i * x i) +
      (2 * slope r * (m - slope r * y) - 2 * y / L22 r) * (e i * z i) := by
    unfold dualNormSq
    ring
  simp only [H, sum_add_distrib, sum_sub_distrib, ← mul_sum, he, hm, hy]
  simp only [dualNormSq, div_eq_mul_inv] at h ⊢
  linarith only [h, sq_nonneg (m - slope r * y)]

def charge (C b χ : ℝ) := C ^ 2 / (2 * (b + Real.sqrt (b ^ 2 + χ * C ^ 2)))

theorem charge_id {C b χ : ℝ} (hb : 0 < b) (hχ : 0 ≤ χ) (y : ℝ) :
    (b * y + charge C b χ) ^ 2 - C ^ 2 * (y - χ * y ^ 2) =
    (Real.sqrt (b ^ 2 + χ * C ^ 2) * y - charge C b χ) ^ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ b ^ 2 + χ * C ^ 2 by positivity)
  have he : charge C b χ * (2 * (b + Real.sqrt (b ^ 2 + χ * C ^ 2))) = C ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [congrArg (· * y ^ 2) hs, congrArg (· * y) he]

theorem paired_charge_32c {C b χ y : ℝ} (hb : 0 < b) (hχ : 0 ≤ χ)
    (hy : 0 ≤ y) (hd : 0 ≤ y - χ * y ^ 2) :
    C * Real.sqrt (y - χ * y ^ 2) - b * y ≤
      C ^ 2 / (2 * (b + Real.sqrt (b ^ 2 + χ * C ^ 2))) := by
  change _ ≤ charge C b χ
  rw [sub_le_iff_le_add', ← Real.sqrt_sq (show 0 ≤ b * y + charge C b χ by
    unfold charge; positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hd]
  exact sub_nonneg.mp ((charge_id (C := C) hb hχ y).symm ▸
    sq_nonneg (Real.sqrt (b ^ 2 + χ * C ^ 2) * y - charge C b χ))

theorem charge_attained {C b χ : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (hχ : 0 ≤ χ) :
    ∃ y : ℝ, 0 ≤ y ∧ 0 ≤ y - χ * y ^ 2 ∧
      C * Real.sqrt (y - χ * y ^ 2) - b * y = charge C b χ := by
  let S := Real.sqrt (b ^ 2 + χ * C ^ 2)
  have hs : 0 < S := by unfold S; positivity
  have hs2 : S ^ 2 = b ^ 2 + χ * C ^ 2 := Real.sq_sqrt (by positivity)
  have ht : 0 ≤ charge C b χ := by unfold charge; positivity
  have he : 2 * χ * charge C b χ = S - b := by
    apply mul_right_cancel₀ (show 2 * (b + S) ≠ 0 by positivity)
    rw [mul_assoc, show charge C b χ * (2 * (b + S)) = C ^ 2 from div_mul_cancel₀ _ (by positivity)]
    linarith only [hs2]
  let y := charge C b χ / S
  have hy : 0 ≤ y := div_nonneg ht hs.le
  have hs' : S * y = charge C b χ := mul_div_cancel₀ _ hs.ne'
  have hχy : χ * y ≤ 1 := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [he, congrArg (fun z => 2 * χ * z) hs', hs, hb]
  have hd : 0 ≤ y - χ * y ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hχy hy]
  refine ⟨y, hy, hd, sub_eq_iff_eq_add'.mpr ?_⟩
  have h := charge_id (C := C) hb hχ y
  rw [hs', sub_self, zero_pow (by decide : 2 ≠ 0)] at h
  have hsq : (C * Real.sqrt (y - χ * y ^ 2)) ^ 2 = (b * y + charge C b χ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hd]
    exact (sub_eq_zero.mp h).symm
  nlinarith only [hsq, show 0 ≤ C * Real.sqrt (y - χ * y ^ 2) by positivity,
    show 0 ≤ b * y + charge C b χ by positivity]

theorem paired_cost {A E B b y : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E) (hl : 0 < B)
    (hb : 0 < b) (hy : 0 ≤ y) (hd : 0 ≤ y - y ^ 2 / B) :
    A * Real.sqrt (y - y ^ 2 / B) + E * Real.sqrt y - b * y ≤
      charge (A + E) b (A / (A + E) / B) := by
  rcases (add_nonneg ha he).eq_or_lt with h|h
  · have haz : A = 0 := by linarith
    have hez : E = 0 := by linarith
    simp [haz, hez, charge, mul_nonneg hb.le hy]
  let χ := A / (A + E) / B
  have hχ : 0 ≤ χ := by unfold χ; positivity
  have hrad : (A + E) * (y - χ * y ^ 2) = A * (y - y ^ 2 / B) + E * y := by
    unfold χ
    field_simp
    ring
  have hx : 0 ≤ y - χ * y ^ 2 :=
    nonneg_of_mul_nonneg_right (show 0 ≤ (A + E) * (y - χ * y ^ 2) by rw [hrad]; positivity) h
  apply le_trans _ (paired_charge_32c (C := A + E) hb hχ hy hx)
  apply sub_le_sub_right
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hx, sq (A + E), mul_assoc, hrad]
  linarith only [mul_nonneg (mul_nonneg ha he)
      (sq_nonneg (Real.sqrt (y - y ^ 2 / B) - Real.sqrt y)),
    congrArg (fun z => (A ^ 2 + A * E) * z) (Real.sq_sqrt hd),
    congrArg (fun z => (E ^ 2 + A * E) * z) (Real.sq_sqrt hy)]

end PermR107Core
