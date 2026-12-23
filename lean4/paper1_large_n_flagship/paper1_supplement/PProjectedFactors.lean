import PermExit1P1.Dilation
import PermExit1P1.FourthMass

/-! Projected traces in the singular-vector coordinates of an arbitrary
finite complex matrix. Zero singular values give zero left columns. -/

noncomputable section
namespace Paper1.Projected
open Perm86.P1 Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I] {P : Matrix I I ℂ}

omit [DecidableEq I] in
/-- The Hilbert space norm of a column is determined by its Gram entry. -/
private theorem gram (A : Matrix I I ℂ) (i : I) :
    (Aᴴ*A) i i = (energy (A.col i) : ℂ) :=
  energyPair (A.col i)

private theorem unitColumn (U : Matrix I I ℂ) (hu : contractive U) (i : I) :
    energy (U.col i) ≤ 1 := by
  have h := hu (Pi.single i 1)
  rw [mulVec_single_one] at h
  refine h.trans ?_
  rw [energy,sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

/-- The right factor is unitary. Only contractivity is needed on the
left, so the decomposition needs no arbitrary completion of a basis. -/
theorem singularFactors (A : Matrix I I ℂ) :
    (∀ i, √(sqEig A i) ≤ ‖A‖) ∧
    ∃ U V : Matrix I I ℂ, contractive U ∧ contractive V ∧
      A = U * diagonal (fun i => (√(sqEig A i) : ℂ)) * Vᴴ := by
  let h := posSemidef_conjTranspose_mul_self A
  let V := h.1.eigenvectorUnitary.val
  let B := A*V
  let s : I → ℂ := fun i => (√(sqEig A i) : ℂ)
  let D := diagonal s
  let J := diagonal fun i => (s i)⁻¹
  have hv : Vᴴ * V = 1 := h.1.eigenvectorUnitary.property.1
  have hv' : V * Vᴴ = 1 := h.1.eigenvectorUnitary.property.2
  have cv : contractive V := psdContract _ (by rw [hv,sub_self]; exact PosSemidef.zero)
  have hb : Bᴴ * B = diagonal fun i => (sqEig A i : ℂ) := by
    have h₀ := h.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h₀
    unfold B
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ Aᴴ A]
    exact h₀
  constructor
  · intro i
    have eq : energy (B.col i) = sqEig A i := by
      apply Complex.ofReal_injective
      rw [← gram,hb,diagonal_apply_eq]
    rw [← eq]
    exact (opAction A (V.col i)).trans (mul_le_of_le_one_right (norm_nonneg _)
      (by simpa using Real.sqrt_le_sqrt (unitColumn V cv i)))
  have hD : Bᴴ * B = D * D := by
    unfold D
    rw [hb,diagonal_mul_diagonal]
    congr 1
    funext i
    unfold s
    rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (show 0 ≤ sqEig A i from h.eigenvalues_nonneg i)]
  have hJ : Jᴴ = J := by
    unfold J
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp [s]
  have hDJ : D * J * D = D := by
    unfold D J
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : s i = 0 <;> simp [hi]
  have recover : B * J * D = B := by
    have h₀ : (Bᴴ*B) * (J*D-1) = 0 := by
      rw [hD,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc,← Matrix.mul_assoc D J D,hDJ,sub_self]
    have e := (conjTranspose_mul_self_mul_eq_zero B _).mp h₀
    rwa [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,sub_eq_zero] at e
  refine ⟨B*J,V,?_,cv,?_⟩
  · apply psdContract
    rw [conjTranspose_mul,hJ,← Matrix.mul_assoc,Matrix.mul_assoc J Bᴴ B,hD]
    unfold J D
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_mul_diagonal,
      ← diagonal_one,diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    change 0 ≤ 1 - (s i)⁻¹ * (s i * s i) * (s i)⁻¹
    by_cases hi : s i = 0
    · simp [hi]
    · rw [← mul_assoc,inv_mul_cancel₀ hi,one_mul,mul_inv_cancel₀ hi,sub_self]
  · change A = B * J * D * Vᴴ
    rw [recover]
    unfold B
    rw [Matrix.mul_assoc,hv',Matrix.mul_one]

theorem traceRank (idemp : P * P = P) : P.trace = (P.rank:ℂ) := by
  have he : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P ∘ₗ Matrix.toLin' P = _
    rw [← Matrix.toLin'_mul,idemp]
  rw [← Matrix.trace_toLin'_eq]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he).trace

omit [DecidableEq I] in
private theorem total (A : Matrix I I ℂ) :
    ∑ i, energy (A.col i) = (Aᴴ*A).trace.re := by
  simp only [Matrix.trace,diag_apply,gram,← Complex.ofReal_sum,Complex.ofReal_re]

/-- Bessel's inequality for the columns after orthogonal projection. -/
private theorem columns (ph : Pᴴ = P) (pp : P * P = P)
    (U : Matrix I I ℂ) (hu : contractive U) :
    (∀ i, energy ((P*U).col i) ≤ 1) ∧
    ∑ i, energy ((P*U).col i) ≤ (P.rank:ℝ) := by
  have cp : contractive P := by
    apply psdContract
    have h := posSemidef_conjTranspose_mul_self (1-P)
    rw [conjTranspose_sub,conjTranspose_one,ph,sub_mul,one_mul,mul_sub,mul_one,pp,
      sub_self,sub_zero] at h
    rwa [ph,pp]
  constructor
  · exact fun i => (cp (U.col i)).trans (unitColumn U hu i)
  · calc
      _ = ∑ i, energy ((P*U)ᴴ.col i) := by
        rw [total,total,conjTranspose_conjTranspose,trace_mul_comm]
      _ = ∑ i, energy ((Uᴴ*P).col i) := by rw [conjTranspose_mul,ph]
      _ ≤ ∑ i, energy (P.col i) := sum_le_sum fun i _ => adjContract U hu (P.col i)
      _ = _ := by rw [total,ph,pp,traceRank pp,← Complex.ofReal_natCast,Complex.ofReal_re]

omit [DecidableEq I] in
private theorem cross (X Y : Matrix I I ℂ) (i : I) :
    ‖(Xᴴ*Y) i i‖ ≤ (energy (X.col i)+energy (Y.col i))/2 := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  unfold energy
  rw [← sum_add_distrib,Finset.sum_div]
  refine sum_le_sum fun j _ => ?_
  rw [conjTranspose_apply,norm_mul,norm_star,col_apply,col_apply]
  nlinarith only [sq_nonneg (‖X j i‖ - ‖Y j i‖)]

/-- A weight bound before division by the matrix size. Each weight
is at most one, and their sum is at most the projection rank. -/
theorem traceWeights (ph : Pᴴ = P) (pp : P * P = P) (A : Matrix I I ℂ) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧
      (∑ i, w i) ≤ (P.rank:ℝ) ∧
      ‖(P*A).trace‖ ≤ ∑ i, w i * √(sqEig A i) := by
  obtain ⟨U,V,hu,hv,hA⟩ := (singularFactors A).2
  obtain ⟨bu,tu⟩ := columns ph pp U hu
  obtain ⟨bv,tv⟩ := columns ph pp V hv
  let w := fun i => (energy ((P*V).col i) + energy ((P*U).col i))/2
  refine ⟨w,fun i => div_nonneg (add_nonneg (energyNonneg _) (energyNonneg _)) (by norm_num),
    fun i => by unfold w; linarith only [bu i,bv i],?_,?_⟩
  · unfold w
    rw [← Finset.sum_div,sum_add_distrib]
    linarith only [tu,tv]
  · let D := diagonal fun i => (√(sqEig A i) : ℂ)
    have ht : (P*A).trace = ((P*V)ᴴ * (P*U) * D).trace := by
      have he : (P*V)ᴴ * (P*U) = Vᴴ * P * U := by
        rw [conjTranspose_mul,ph,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ P P,pp]
      rw [he]
      change A = U * D * Vᴴ at hA
      rw [hA,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]
    rw [ht,Matrix.trace]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [diag_apply,mul_diagonal,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (cross _ _ i) (Real.sqrt_nonneg _)

end Paper1.Projected
