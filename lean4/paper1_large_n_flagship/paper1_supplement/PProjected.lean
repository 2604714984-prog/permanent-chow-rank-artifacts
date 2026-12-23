import PProjectedFactors

/-! The two projected-trace bounds at the end of Appendix B.
Both estimates use the complex modulus. The operator norm is the norm
on Euclidean space, and the finite exponent is any real number ≥ 1. -/

noncomputable section
namespace Paper1
open Perm86.P1 Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Projected
variable {I : Type} [Fintype I] [DecidableEq I] {P : Matrix I I ℂ}

def normalizedTrace (A : Matrix I I ℂ) : ℂ := A.trace / (Fintype.card I : ℂ)

theorem projectionDensity (pp : P * P = P) :
    normalizedTrace P = (((P.rank:ℝ)/Fintype.card I : ℝ) : ℂ) := by
  rw [normalizedTrace,traceRank pp,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]

private theorem normalizedWeights (ph : Pᴴ = P) (pp : P * P = P)
    {v : ℝ} (hv : normalizedTrace P = (v:ℂ)) (A : Matrix I I ℂ) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1/(Fintype.card I:ℝ)) ∧
      (∑ i, w i) ≤ v ∧ ‖normalizedTrace (P*A)‖ ≤ ∑ i, w i * √(sqEig A i) := by
  obtain ⟨w,nn,cap,tot,h⟩ := traceWeights ph pp A
  have e : (P.rank:ℝ)/Fintype.card I = v :=
    Complex.ofReal_injective ((projectionDensity pp).symm.trans hv)
  refine ⟨fun i => w i / Fintype.card I, fun i => div_nonneg (nn i) (by positivity),
    fun i => div_le_div_of_nonneg_right (cap i) (by positivity), ?_, ?_⟩
  · rw [← Finset.sum_div,← e]
    exact div_le_div_of_nonneg_right tot (by positivity)
  · rw [normalizedTrace,norm_div,Complex.norm_natCast]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right h (by positivity)

/-- The two projection estimates for every finite square complex matrix.
At exponent one and projection zero, the first estimate gives the
sharper zero right-hand side without any use of a zero-th power. -/
theorem bounds (ph : Pᴴ = P) (pp : P*P = P)
    {v : ℝ} (hv : normalizedTrace P = (v:ℂ)) (A : Matrix I I ℂ) :
    ‖normalizedTrace (P*A)‖ ≤ v * ‖A‖ ∧
    ∀ l : ℝ, 1 ≤ l → ‖normalizedTrace (P*A)‖ ≤ v^(1-1/l) * schatten l A := by
  obtain ⟨w,hw,cap,tot,h⟩ := normalizedWeights ph pp hv A
  have nn : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw i
  have pv := nn.trans tot
  constructor
  · apply h.trans
    calc
      _ ≤ ∑ i, w i * ‖A‖ :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((singularFactors A).1 i) (hw i)
      _ ≤ v * ‖A‖ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right tot (norm_nonneg _)
  intro l hl
  have hp : 0 < l := by linarith
  have he : 0 ≤ 1-1/l := sub_nonneg.mpr ((div_le_one hp).mpr hl)
  have hs (i : I) : 0 ≤ sqEig A i :=
    (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i
  have hsqrt (i : I) : (√(sqEig A i))^l = (sqEig A i)^(l/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (hs i),show (1/2:ℝ)*l = l/2 by ring]
  have mass : ∑ i, w i * (√(sqEig A i))^l ≤
      (∑ i, (sqEig A i)^(l/2)) / (Fintype.card I:ℝ) := by
    rw [Finset.sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [hsqrt]
    apply (mul_le_mul_of_nonneg_right (cap i) (Real.rpow_nonneg (hs i) (l/2))).trans
    rw [one_div,inv_mul_eq_div]
  have z : 0 ≤ ∑ i, w i * (√(sqEig A i))^l :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (sqrt_nonneg _) _)
  exact (h.trans (weightedPower w (fun i => √(sqEig A i)) hw
    (fun _ => sqrt_nonneg _) hl)).trans (mul_le_mul
      (Real.rpow_le_rpow nn tot he)
      (Real.rpow_le_rpow z mass (by positivity : 0 ≤ 1/l))
      (Real.rpow_nonneg z _) (Real.rpow_nonneg pv _))

omit [DecidableEq I] in
theorem zeroProjection (A : Matrix I I ℂ) :
    ‖normalizedTrace ((0 : Matrix I I ℂ)*A)‖ = 0 := by
  simp [normalizedTrace]

end Projected

/-- The same bounds in the original layer notation, with exactly l. -/
theorem projectedSchatten {N j : ℕ} {P : LayerOp N j} (hp : Projector P)
    (A : LayerOp N j) :
    ‖normalized (P*A)‖ ≤ densityOf P.mulVecLin.range * ‖A‖ ∧
    ∀ l : ℝ, 1 ≤ l →
      ‖normalized (P*A)‖ ≤ densityOf P.mulVecLin.range^(1-1/l) * schatten l A := by
  have h := Projected.bounds hp.1 hp.2 (Projected.projectionDensity hp.2) A
  have eq : (P.rank:ℝ)/N.choose j = densityOf P.mulVecLin.range := rfl
  simpa only [Projected.normalizedTrace,normalized,sliceCard,eq] using h

end Paper1
