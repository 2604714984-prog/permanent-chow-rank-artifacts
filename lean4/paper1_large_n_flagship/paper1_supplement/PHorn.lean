import PSingular
import PLogMajor

/-! Appendix B(i). The norm determinant is the k-dimensional volume
factor. Multiplicativity on the actual image includes the singular case. -/
noncomputable section
namespace Paper1.Schatten
open Finset Module LinearMap
open scoped InnerProductSpace
set_option maxHeartbeats 1800000
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem restrict_le (T : E →ₗ[ℂ] F) (P : Submodule ℂ E) (i : ℕ) :
    (T.domRestrict P).singularValues i ≤ T.singularValues i := by
  by_cases h : i < finrank ℂ P
  · let S := T.domRestrict P
    let U := leading S h
    refine minmax T (P.subtype.comp U.subtype) (fun _ => rfl)
      (by rw [show finrank ℂ U = i+1 from leading_dim S h]; omega)
      (h.trans_le (Submodule.finrank_le P)) ?_
    exact leading_lb S h
  rw [singularValues_of_finrank_le _ (le_of_not_gt h)]
  exact T.singularValues_nonneg i

theorem restrict_first (T : E →ₗ[ℂ] F) {k : ℕ} (hk : k ≤ finrank ℂ E)
    {i : ℕ} (hi : i < k) :
    (T.domRestrict (leading T hk)).singularValues i = T.singularValues i := by
  refine le_antisymm (restrict_le ..) ?_
  have hs : i+1 ≤ finrank ℂ E := hi.trans_le hk
  exact minmax (T.domRestrict (leading T hk)) (Submodule.inclusion (leading_le T hs hk hi))
    (fun _ => rfl) (by rw [leading_dim];omega) (by rw [leading_dim];omega) (leading_lb T hs)

theorem upper_volume (T : E →ₗ[ℂ] F) (P : Submodule ℂ E) :
    (T.domRestrict P).normDet ≤ ∏ i ∈ range (finrank ℂ P), T.singularValues i := by
  rw [normDet_eq_prod_singularValues]
  exact prod_le_prod₀ (fun i _ => singularValues_nonneg _ i) (fun i _ => restrict_le _ _ i)

theorem volume_first (T : E →ₗ[ℂ] F) {k : ℕ} (hk : k ≤ finrank ℂ E) :
    (T.domRestrict (leading T hk)).normDet = ∏ i ∈ range k, T.singularValues i := by
  rw [normDet_eq_prod_singularValues,leading_dim]
  exact prod_congr rfl (fun i hi => restrict_first T hk (mem_range.mp hi))

theorem horn (A : F →ₗ[ℂ] G) (B : E →ₗ[ℂ] F) (k : ℕ) (hk : k ≤ finrank ℂ E) :
    ∏ i ∈ range k, (A.comp B).singularValues i ≤
      ∏ i ∈ range k, A.singularValues i * B.singularValues i := by
  let P := leading (A.comp B) hk
  let f := B.domRestrict P
  have ep : finrank ℂ P = k := leading_dim _ hk
  have h : (A.comp B).domRestrict P = A.comp f := rfl
  rw [← volume_first _ hk,h,normDet_comp,prod_mul_distrib]
  by_cases he : finrank ℂ f.range = k
  · have a := upper_volume A f.range
    have b := upper_volume B P
    rw [he] at a
    rw [ep] at b
    exact mul_le_mul a b f.normDet_nonneg (prod_nonneg fun i _ => singularValues_nonneg _ i)
  have ne : (Module.finrank ℂ f.range) ≠ Module.finrank ℂ ↥P := ep.symm ▸ he
  have z : f.normDet = 0 := normDet_eq_zero_iff_rank_range_ne.mpr ne
  rw [z,mul_zero]
  exact mul_nonneg (prod_nonneg fun i _ => singularValues_nonneg _ i)
    (prod_nonneg fun i _ => singularValues_nonneg _ i)

theorem product_moment (A : F →ₗ[ℂ] G) (B : E →ₗ[ℂ] F) {r : ℝ} (hr : 0 < r) :
    ∑ i ∈ range (finrank ℂ E), (A.comp B).singularValues i ^ r ≤
      ∑ i ∈ range (finrank ℂ E), A.singularValues i ^ r * B.singularValues i ^ r := by
  let v := fun i => A.singularValues i * B.singularValues i
  have nn : ∀ i, 0 ≤ v i := fun i => mul_nonneg (singularValues_nonneg _ _) (singularValues_nonneg _ _)
  have dec : Antitone v := fun i j hij =>
    mul_le_mul (A.singularValues_antitone hij) (B.singularValues_antitone hij)
      (B.singularValues_nonneg _) (A.singularValues_nonneg _)
  refine (powers (singularValues_nonneg _) nn (A.comp B).singularValues_antitone
    dec (horn A B) hr).trans_eq ?_
  exact sum_congr rfl (fun i _ => Real.mul_rpow (A.singularValues_nonneg i)
    (B.singularValues_nonneg i))

end Paper1.Schatten
