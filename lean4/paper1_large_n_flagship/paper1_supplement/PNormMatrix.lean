import PNormScalar
import PSingular
import PermExit1P1.Jensen
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
Identify the original normalized Schatten expression and the Euclidean
operator norm with the corresponding entries of the singular-value scale.
-/

noncomputable section
namespace Paper1.Schatten
open Finset Matrix Module
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

section
variable {m : Type} [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
private theorem eigenvalues_eq {S T : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m}
    (h : S = T) (hs : S.IsSymmetric) (ht : T.IsSymmetric) :
    hs.eigenvalues finrank_euclideanSpace = ht.eigenvalues finrank_euclideanSpace := by
  subst T
  rfl

theorem matrix_sq_singular (A : Matrix m m ℂ) (i : Fin (Fintype.card m)) :
    (posSemidef_conjTranspose_mul_self A).1.eigenvalues₀ i =
      (Matrix.toEuclideanLin A).singularValues i ^ 2 := by
  let T := Matrix.toEuclideanLin A
  have hGram : Matrix.toEuclideanLin (Aᴴ * A) = (LinearMap.adjoint T).comp T := by
    unfold T
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_mul (v₂ := (EuclideanSpace.basisFun m ℂ).toBasis)]
  have h := eigenvalues_eq hGram
    (isSymmetric_toEuclideanLin_iff.mpr (posSemidef_conjTranspose_mul_self A).1)
    T.isSymmetric_adjoint_comp_self
  exact (congrFun h i).trans (T.sq_singularValues_fin finrank_euclideanSpace i).symm

/-- The original definition uses powers of the eigenvalues of Aᴴ A. -/
theorem matrix_lp (A : Matrix m m ℂ) (p : ℝ) :
    Perm86.P1.schatten p A = lp (Fintype.card m) p (Matrix.toEuclideanLin A).singularValues := by
  let e : m ≃ Fin (Fintype.card m) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have hs : (∑ i, Perm86.P1.sqEig A i ^ (p / 2)) =
      ∑ i ∈ range (Fintype.card m), (Matrix.toEuclideanLin A).singularValues i ^ p := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv e _ _ (fun i => ?_)
    change (posSemidef_conjTranspose_mul_self A).1.eigenvalues₀ (e i) ^ (p / 2) = _
    rw [matrix_sq_singular, ← Real.rpow_natCast_mul
      ((Matrix.toEuclideanLin A).singularValues_nonneg _), Nat.cast_ofNat,
      mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  unfold Perm86.P1.schatten lp
  rw [hs]

end

/-- The largest singular value gives the operator norm, also on the zero space. -/
theorem op_sup {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (T : E →ₗ[ℂ] F) :
    ‖T.toContinuousLinearMap‖ = T.singularValues 0 := by
  apply le_antisymm
  · refine T.toContinuousLinearMap.opNorm_le_bound (T.singularValues_nonneg _) (fun x => ?_)
    change ‖T x‖ ≤ T.singularValues 0 * ‖x‖
    apply le_of_sq_le_sq _ (mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _))
    rw [mul_pow, energy, ← (rightBasis T).sum_sq_norm_inner_right x, Finset.mul_sum]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (T.singularValues_nonneg i) (T.singularValues_antitone (Nat.zero_le _)) 2)
      (sq_nonneg _))
  · by_cases hz : finrank ℂ E ≤ 0
    · rw [T.singularValues_of_finrank_le hz]
      exact norm_nonneg _
    have hk : 0 + 1 ≤ finrank ℂ E := Nat.lt_of_not_ge hz
    let i : Fin (finrank ℂ E) := ⟨0, hk⟩
    let x := rightBasis T i
    have hx : ‖x‖ = 1 := (rightBasis T).orthonormal.1 i
    have hxL : x ∈ leading T hk := Submodule.subset_span ⟨⟨0, by decide⟩, rfl⟩
    have ht := leading_lb T hk ⟨x, hxL⟩
    change T.singularValues 0 ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 at ht
    rw [hx, one_pow, mul_one] at ht
    have h := T.toContinuousLinearMap.le_opNorm x
    rw [hx, mul_one] at h
    exact (le_of_sq_le_sq ht (norm_nonneg _)).trans h

theorem matrix_sup {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    ‖A‖ = (Matrix.toEuclideanLin A).singularValues 0 :=
  op_sup (Matrix.toEuclideanLin A)

end Paper1.Schatten
