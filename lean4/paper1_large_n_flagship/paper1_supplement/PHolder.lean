import PHorn
import PNormScalar

/-! Normalized Schatten Hölder, including each mixed infinite endpoint. -/
noncomputable section
namespace Paper1.Schatten
open Finset Module LinearMap
open scoped InnerProductSpace
set_option maxHeartbeats 1800000
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem lp_comp (A : F →ₗ[ℂ] G) (B : E →ₗ[ℂ] F) {r : ℝ} (hr : 0 < r) :
    lp (finrank ℂ E) r (A.comp B).singularValues ≤
      lp (finrank ℂ E) r (fun i => A.singularValues i * B.singularValues i) := by
  refine lp_mono (singularValues_nonneg _) hr ((product_moment A B hr).trans_eq ?_)
  exact sum_congr rfl fun i _ => (Real.mul_rpow
    (A.singularValues_nonneg i) (B.singularValues_nonneg i)).symm

theorem holder (A B : E →ₗ[ℂ] E) {p q r : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (he : 1/p+1/q = 1/r) :
    lp (finrank ℂ E) r (A.comp B).singularValues ≤
      lp (finrank ℂ E) p A.singularValues * lp (finrank ℂ E) q B.singularValues :=
  (lp_comp A B (lt_of_lt_of_le zero_lt_one hr)).trans
    (lp_product (singularValues_nonneg _) (singularValues_nonneg _) hp hq hr he)

theorem mixed (A B : E →ₗ[ℂ] E) {p : ℝ} (hp : 1 ≤ p) :
    lp (finrank ℂ E) p (A.comp B).singularValues ≤
      A.singularValues 0 * lp (finrank ℂ E) p B.singularValues ∧
    lp (finrank ℂ E) p (A.comp B).singularValues ≤
      lp (finrank ℂ E) p A.singularValues * B.singularValues 0 := by
  have pos := lt_of_lt_of_le zero_lt_one hp
  have nn (i : ℕ) : 0 ≤ A.singularValues i * B.singularValues i :=
    mul_nonneg (A.singularValues_nonneg i) (B.singularValues_nonneg i)
  constructor
  · rw [← lp_scale (B.singularValues_nonneg) hp (A.singularValues_nonneg 0)]
    refine (lp_comp A B pos).trans (lp_mono nn pos (sum_le_sum fun i _ => ?_))
    exact Real.rpow_le_rpow (nn i) (mul_le_mul_of_nonneg_right
      (A.singularValues_antitone (Nat.zero_le i)) (B.singularValues_nonneg i)) pos.le
  · rw [mul_comm,← lp_scale A.singularValues_nonneg hp (B.singularValues_nonneg 0)]
    refine (lp_comp A B pos).trans (lp_mono nn pos (sum_le_sum fun i _ => ?_))
    refine Real.rpow_le_rpow (nn i) ?_ pos.le
    rw [mul_comm (B.singularValues 0)]
    exact mul_le_mul_of_nonneg_left
      (B.singularValues_antitone (Nat.zero_le i)) (A.singularValues_nonneg i)

end Paper1.Schatten
