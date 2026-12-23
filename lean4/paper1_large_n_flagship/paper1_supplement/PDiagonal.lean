import PSingular

/-! Left singular vectors on the support, extended by zero on its
complement. Bessel's inequality remains valid for this whole family. -/
noncomputable section
namespace Paper1.Schatten
open Finset Module LinearMap
open scoped InnerProductSpace
set_option maxHeartbeats 1800000
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

def left (T : E →ₗ[ℂ] F) (i : Fin (finrank ℂ E)) :=
  ((T.singularValues i : ℂ)⁻¹) • T (rightBasis T i)

theorem length (T : E →ₗ[ℂ] F) (i : Fin (finrank ℂ E)) :
    ‖T (rightBasis T i)‖ = T.singularValues i := by
  have eq := adjoint_inner_right T (rightBasis T i) (T (rightBasis T i))
  rw [eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    (rightBasis T).orthonormal.1 i] at eq
  apply (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg _)).mp
  simpa only [RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_one,one_pow,mul_one,
    Complex.ofReal_pow,← Complex.ofReal_inj] using eq.symm

theorem multiply_left (T : E →ₗ[ℂ] F) (i : Fin (finrank ℂ E)) :
    T (rightBasis T i) = (T.singularValues i : ℂ) • left T i := by
  by_cases z : T.singularValues i = 0
  · rw [z,Complex.ofReal_zero,zero_smul]
    exact norm_eq_zero.mp ((length _ _).trans z)
  exact (smul_inv_smul₀ (by exact_mod_cast z : (T.singularValues i : ℂ) ≠ 0) _).symm

theorem left_norm (T : E →ₗ[ℂ] F) (i : Fin (finrank ℂ E)) :
    ‖left T i‖ = if T.singularValues i = 0 then 0 else 1 := by
  rw [left,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (T.singularValues_nonneg i),length]
  split
  · simp_all
  · exact inv_mul_cancel₀ (by assumption)

theorem left_le (T : E →ₗ[ℂ] F) (i : Fin (finrank ℂ E)) : ‖left T i‖ ≤ 1 := by
  rw [left_norm]; split <;> norm_num

theorem left_bessel (T : E →ₗ[ℂ] F) (y : F) :
    ∑ i, ‖inner ℂ (left T i) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  let s := univ.filter fun i : Fin (finrank ℂ E) => T.singularValues i ≠ 0
  have hv : Orthonormal ℂ (fun i : s => left T i) := by
    constructor
    · intro i
      exact (left_norm T _).trans (ite_eq_right (mem_filter.mp i.property).2)
    intro i j h
    dsimp only [left]
    rw [inner_smul_left,inner_smul_right, ← adjoint_inner_right,eigen,inner_smul_right,
      (rightBasis T).orthonormal.2 (fun eq => h (Subtype.ext eq))]
    simp
  have q := hv.sum_inner_products_le (s := univ) y
  rw [← sum_subtype s (fun _ => Iff.rfl) (fun i => ‖inner ℂ (left T i) y‖^2)] at q
  refine le_trans (le_of_eq (sum_subset (filter_subset _ _) ?_).symm) q
  intro i _ h
  have z : T.singularValues i = 0 := by simpa [s] using h
  simp [left,z]

theorem left_read (T : E →ₗ[ℂ] F) (i : Fin (finrank ℂ E)) :
    ‖inner ℂ (left T i) (T (rightBasis T i))‖ = T.singularValues i := by
  rw [multiply_left, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (T.singularValues_nonneg _),inner_self_eq_norm_sq_to_K,left_norm]
  split
  · simp_all
  · simp

theorem expansion (T : E →ₗ[ℂ] F) (x : E) (y : F) :
    ‖inner ℂ y (T x)‖ ≤
      ∑ i : Fin (finrank ℂ E), ((‖inner ℂ (rightBasis T i) x‖ ^ 2 +
        ‖inner ℂ (left T i) y‖ ^ 2)/2) * T.singularValues i := by
  conv_lhs => rw [← (rightBasis T).sum_repr' x,map_sum,inner_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [map_smul, multiply_left,inner_smul_right,inner_smul_right,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (T.singularValues_nonneg _),
    norm_inner_symm y (left T i),mul_comm (T.singularValues i),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg (‖inner ℂ (rightBasis T i) x‖ - ‖inner ℂ (left T i) y‖)])
    (T.singularValues_nonneg i)

end Paper1.Schatten
