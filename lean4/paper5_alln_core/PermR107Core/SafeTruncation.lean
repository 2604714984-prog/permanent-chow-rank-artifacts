module
public import PermR107Core.Truncation
public import PermR107Core.Jacobi
public import PermR107Core.Paired
public import PermR107Core.SpectralShiftAndCoupling

@[expose] public section
noncomputable section
namespace PermR107Core
open Finset Shift
open scoped MatrixOrder ComplexOrder

section Matrix
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike 𝕜]
  {X : Matrix ι ι 𝕜}

omit [Nonempty ι] in
theorem trace_function_sq (hX : X.IsHermitian) (f : ℝ → ℝ) :
    τ ((cfc f X)^2) = ∑ i, (1 / (Fintype.card ι : ℝ)) * f (hX.eigenvalues i) ^ 2 := by
  rw [sq, cfc_product hX, τ_cfc hX, sum_div]
  exact sum_congr rfl fun i _ => by ring

/-- (107-1) for the normalized trace of a real symmetric or complex Hermitian matrix. -/
theorem safe_quadratic_matrix (hX : X.IsHermitian) {a b c κ v R : ℝ}
    (h₁ : τ X = 0) (h₂ : τ (X^2) = v) (h₃ : τ (X^3) ≤ κ*v)
    (h₄ : τ (X^4) - v^2 ≤ R) (ha : 0 < a) (hb : 0 ≤ b)
    (hr : 0 < a^2 + 2*a*b - c) :
    let u := a + Real.sqrt (a^2 + 2*a*b - c)
    let t := τ ((cfc (fun x : ℝ => x^2 + 2*b*x - c) X)^2) / (2*(u+b))^2
    τ ((cfc (fun x : ℝ => max (x-a) 0) X)^2) ≤ t ∧
    t ≤ (R + (v-c)^2 + 4*b^2*v + 4*b*κ*v) / (4*(u+b)^2) := by
  have hm : (∑ _ : ι, 1 / (Fintype.card ι : ℝ)) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hx := τ_power hX 1
  simp only [pow_one, h₁] at hx
  rw [τ_power hX] at h₂ h₃ h₄
  dsimp only
  rw [trace_function_sq hX, trace_function_sq hX]
  exact (safe_quadratic_truncation _ hX.eigenvalues (fun _ => by positivity)
    hm hx.symm h₂ h₃ h₄ ha hb hr).2.2.2

theorem safe_quadratic_four_matrix (hX : X.IsHermitian) {a κ v R : ℝ}
    (h₁ : τ X = 0) (h₂ : τ (X^2) = v) (h₃ : τ (X^3) ≤ κ*v)
    (h₄ : τ (X^4) - v^2 ≤ R) (ha : 1 / 16 ≤ a) (hv : 0 ≤ v) :
    τ ((cfc (fun x : ℝ => max (x-a) 0) X)^2) ≤
      (R + v ^ 2 / 4 + 64 * v ^ 3 + 16 * κ * v ^ 2) / (4 * D4 a v ^ 2) := by
  have hm : (∑ _ : ι, 1 / (Fintype.card ι : ℝ)) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hx := τ_power hX 1
  simp only [pow_one, h₁] at hx
  rw [τ_power hX] at h₂ h₃ h₄
  rw [trace_function_sq hX]
  exact safe_quadratic_four _ hX.eigenvalues (fun _ => by positivity)
    hm hx.symm h₂ h₃ h₄ ha hv

end Matrix

section Pairing
variable {ι : Type*} [Fintype ι]

theorem dual_sum {r : ℝ} (hr : 0 < r) (x z d j : ι → ℝ) :
    ∑ i, (x i * d i + z i * j i) ≤
      Real.sqrt (∑ i, dualNormSq r (x i) (z i)) *
      Real.sqrt (∑ i, pairNormSq r (d i) (j i)) := by
  have hl := lt_of_lt_of_le zero_lt_one (L22_ge_one hr)
  have hu (i : ι) : 0 ≤ dualNormSq r (x i) (z i) := by unfold dualNormSq; positivity
  have hv (i : ι) : 0 ≤ pairNormSq r (d i) (j i) := by rw [pair_factor hr]; positivity
  apply le_trans _ (Real.sum_sqrt_mul_sqrt_le univ hu hv)
  apply sum_le_sum
  intro i _
  rw [← Real.sqrt_mul (hu i)]
  exact Real.le_sqrt_of_sq_le (pair_cauchy hr _ _ _ _)

/-- In a joint eigenbasis the real Hilbert-Schmidt coordinates of the two
tests are sᵢρᵢ and tᵢρᵢ, with ρ the coordinates of ΠU₂. The scalar identity
has coordinates e. The costs include centering both traces. -/
theorem centered_pair_test {r y : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (e ρ s t d j : ι → ℝ) (he : ∑ i, e i ^ 2 = 1)
    (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hρ : ∑ i, ρ i ^ 2 = y) (hy : ∑ i, e i * (t i * ρ i) = y)
    (hd : ∑ i, e i * d i = 0) (hj : ∑ i, e i * j i = 0) :
    0 ≤ y - y ^ 2 / L22 r ∧
    (∑ i, (s i * ρ i * d i + t i * ρ i * j i)) ≤
      Real.sqrt (y - y ^ 2 / L22 r) * Real.sqrt (∑ i, pairNormSq r (d i) (j i)) := by
  let x i := s i * ρ i
  let z i := t i * ρ i
  let m := ∑ i, e i * x i
  have h : (∑ i, dualNormSq r (x i) (z i)) ≤ y := by
    apply le_trans _ hρ.le
    apply sum_le_sum
    intro i _
    calc
      _ = dualNormSq r (s i) (t i) * ρ i ^ 2 := by unfold x z dualNormSq; ring
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (unit_square_dual hr hr' (hs i) (ht i))
  have H := centered_norm_reduction e x z (m := m) he rfl hy h
  have hl := lt_of_lt_of_le zero_lt_one (L22_ge_one hr)
  refine ⟨le_trans (sum_nonneg fun _ _ => by unfold dualNormSq; positivity) H, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt H) (Real.sqrt_nonneg _))
  apply le_trans _ (dual_sum hr _ _ d j)
  have hx (i : ι) : (x i - m * e i) * d i + (z i - y * e i) * j i =
      s i * ρ i * d i + t i * ρ i * j i - m * (e i * d i) - y * (e i * j i) := by
    dsimp [x, z]
    ring
  simp only [hx, sum_sub_distrib, ← mul_sum, hd, hj, mul_zero, sub_zero, le_refl]

/-- The two quadratic-form estimates, the error term and the gap are all
taken on the same test. E is the coefficient of the uncentered error. -/
theorem paired_test_charge {r y l b E δ ℓ Ω : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (e ρ s t d j : ι → ℝ) (he : ∑ i, e i ^ 2 = 1)
    (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hρ : ∑ i, ρ i ^ 2 = y) (hy : ∑ i, e i * (t i * ρ i) = y)
    (hd : ∑ i, e i * d i = 0) (hj : ∑ i, e i * j i = 0)
    (hl : 0 ≤ l) (hb : 0 < b) (he' : 0 ≤ E)
    (hδ : ∑ i, d i ^ 2 ≤ δ ^ 2) (hℓ : ∑ i, j i ^ 2 ≤ l ^ 2 * ℓ ^ 2)
    (hΩ : ∑ i, d i * j i ≤ l * Ω) :
    let A := l * Real.sqrt (L11 r * δ ^ 2 + 2 * L12 r * l * Ω + L22 r * l ^ 2 * ℓ ^ 2)
    l * (∑ i, (s i * ρ i * d i + t i * ρ i * j i)) + E * Real.sqrt y - b * y ≤
      charge (A + E) b (A / (A + E) / L22 r) := by
  intro A
  obtain ⟨hdom,hpair⟩ := centered_pair_test hr hr' e ρ s t d j he hs ht hρ hy hd hj
  have h₁ : 0 ≤ L11 r := by unfold L11; positivity
  have h₂ : 0 ≤ L12 r := by unfold L12; positivity
  have h₃ := lt_of_lt_of_le zero_lt_one (L22_ge_one hr)
  have hcost : (∑ i, pairNormSq r (d i) (j i)) ≤
      L11 r * δ ^ 2 + 2 * L12 r * l * Ω + L22 r * l ^ 2 * ℓ ^ 2 := by
    simp only [pairNormSq, sum_add_distrib, mul_assoc, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hδ h₁, mul_le_mul_of_nonneg_left hℓ h₃.le,
      mul_le_mul_of_nonneg_left hΩ h₂]
  have hy' : 0 ≤ y := hρ ▸ sum_nonneg fun _ _ => sq_nonneg _
  apply le_trans _ (paired_cost (show 0 ≤ A by unfold A; positivity) he' h₃ hb hy' hdom)
  have h := mul_le_mul_of_nonneg_left
    (hpair.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcost) (Real.sqrt_nonneg _))) hl
  unfold A
  linarith only [h]
end Pairing
end PermR107Core

namespace PermR107Core
open Matrix
open scoped MatrixOrder
noncomputable section

def pairMatrix (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![L11 r, L12 r; L12 r, L22 r]

theorem pairMatrix_posDef {r : ℝ} (hr : 0 < r) : (pairMatrix r).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pairMatrix]
  intro x hx
  have hp : 0 < pairNormSq r (x 0) (x 1) := by
    rw [pair_factor hr]
    have hl := lt_of_lt_of_le zero_lt_one (L22_ge_one hr)
    by_cases h : x 0 = 0
    · have h' : x 1 ≠ 0 := fun he => hx (by funext i; fin_cases i <;> assumption)
      simp only [h, mul_zero, add_zero]
      positivity
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (by positivity)
  simp [mulVec, dotProduct, Fin.sum_univ_two, pairMatrix]
  unfold pairNormSq at hp
  linarith only [hp]

/-- Literal Loewner inequality, in addition to the quadratic form version. -/
theorem paired_loewner {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (v : Fin 2 → ℝ) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    vecMulVec v v ≤ pairMatrix r := by
  rw [Matrix.le_iff]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pairMatrix, vecMulVec_apply, mul_comm]
  intro x
  simp [mulVec, dotProduct, Fin.sum_univ_two, pairMatrix, vecMulVec_apply]
  linarith only [paired_psd hr hr' (hv 0) (hv 1) (x 0) (x 1)]

end
end PermR107Core
