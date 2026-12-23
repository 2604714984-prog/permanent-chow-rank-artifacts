import PDiagonal
import PNormScalar
import PermExit1P1.Weighted

/-! The Schatten triangle inequality for the full range of finite exponents.
Measure both summands in the singular vectors of their sum. -/
noncomputable section
namespace Paper1.Schatten
open Finset Module LinearMap
open scoped InnerProductSpace
set_option maxHeartbeats 1800000
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem convex_power {ι : Type} [Fintype ι] (w v : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (h : ∑ i, w i ≤ 1) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i, w i*v i)^p ≤ ∑ i, w i*(v i)^p := by
  have hp' : 0 < p := by linarith
  have a : 0 ≤ ∑ i, w i := sum_nonneg fun _ _ => hw _
  have b : 0 ≤ ∑ i, w i*(v i)^p := sum_nonneg fun i _ =>
    mul_nonneg (hw i) (Real.rpow_nonneg (hv i) _)
  have c := Real.rpow_le_one a h (sub_nonneg.mpr ((div_le_one hp').mpr hp))
  have d := (Perm86.P1.weightedPower w v hw hv hp).trans
    (mul_le_of_le_one_left (Real.rpow_nonneg b _) c)
  apply (Real.rpow_le_rpow (sum_nonneg fun i _ => mul_nonneg (hw i) (hv i)) d hp'.le).trans
  rw [← Real.rpow_mul b,one_div,inv_mul_cancel₀ hp'.ne',Real.rpow_one]

def read (T A : E →ₗ[ℂ] F) (i : ℕ) : ℝ :=
  if h : i < finrank ℂ E then
    ‖inner ℂ (left T ⟨i,h⟩) (A (rightBasis T ⟨i,h⟩))‖ else 0

theorem read_nonneg (T A : E →ₗ[ℂ] F) (i : ℕ) : 0 ≤ read T A i := by
  unfold read
  split <;> positivity

theorem read_fin (T A : E →ₗ[ℂ] F) (i : Fin (finrank ℂ E)) :
    read T A i = ‖inner ℂ (left T i) (A (rightBasis T i))‖ := by
  simp [read,i.isLt]

theorem diagonal_lp (T A : E →ₗ[ℂ] F) {p : ℝ} (hp : 1 ≤ p) :
    lp (finrank ℂ E) p (read T A) ≤ lp (finrank ℂ E) p A.singularValues := by
  let w := fun i j : Fin (finrank ℂ E) => (‖inner ℂ (rightBasis A j) (rightBasis T i)‖^2 +
    ‖inner ℂ (left A j) (left T i)‖^2)/2
  have nn (i j : Fin (finrank ℂ E)) : 0 ≤ w i j := by unfold w; positivity
  have row (i : Fin (finrank ℂ E)) : ∑ j, w i j ≤ 1 := by
    simp only [w,← sum_div,sum_add_distrib,(rightBasis A).sum_sq_norm_inner_right,
      (rightBasis T).orthonormal.1]
    have h := (left_bessel A (left T i)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (left_le T i) 2)
    linarith
  have col (j : Fin (finrank ℂ E)) : ∑ i, w i j ≤ 1 := by
    simp only [w,← sum_div,sum_add_distrib,(rightBasis T).sum_sq_norm_inner_left,
      (rightBasis A).orthonormal.1]
    have h := (left_bessel T (left A j)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (left_le A j) 2)
    simp_rw [norm_inner_symm (left A j)]
    linarith
  have h (i : Fin (finrank ℂ E)) : read T A i ^ p ≤ ∑ j : Fin (finrank ℂ E), w i j * A.singularValues j ^ p := by
    refine le_trans ?_ (convex_power (w i) (fun j : Fin (finrank ℂ E) => A.singularValues j)
      (nn i) (fun j => A.singularValues_nonneg j) (row i) hp)
    rw [read_fin]
    exact Real.rpow_le_rpow (norm_nonneg _) (expansion _ _ _) (by linarith)
  apply lp_mono (read_nonneg T A) (by linarith)
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (A.singularValues_nonneg _) _) (col _)

theorem triangle (A B : E →ₗ[ℂ] F) {p : ℝ} (hp : 1 ≤ p) :
    lp (finrank ℂ E) p (A+B).singularValues ≤
      lp (finrank ℂ E) p A.singularValues + lp (finrank ℂ E) p B.singularValues := by
  let T := A+B
  refine le_trans ?_ (add_le_add (diagonal_lp T A hp) (diagonal_lp T B hp))
  refine le_trans ?_ (lp_sum (read_nonneg T A) (read_nonneg T B) hp)
  apply lp_mono (singularValues_nonneg _) (by linarith)
  apply sum_le_sum
  intro i hi
  let j : Fin (finrank ℂ E) := ⟨i,mem_range.mp hi⟩
  change T.singularValues j ^ p ≤ (read T A j + read T B j)^p
  refine Real.rpow_le_rpow (T.singularValues_nonneg j) ?_ (by linarith)
  rw [← left_read T j,read_fin,read_fin]
  change ‖inner ℂ (left T j) (A (rightBasis T j) + B (rightBasis T j))‖ ≤ _
  rw [inner_add_right]
  exact norm_add_le _ _

end Paper1.Schatten
