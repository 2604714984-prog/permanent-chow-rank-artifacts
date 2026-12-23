import PNormMatrix
import PTriangle
import PHolder
import PProjected

/-! Appendix B in the normalization used by the trace engine. The
infinite endpoints are operator norm statements, with no division by ∞. -/
noncomputable section
namespace Paper1.Schatten
open Matrix Finset Module Perm86.P1
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

variable {m : Type} [Fintype m] [DecidableEq m]

theorem compose (A B : Matrix m m ℂ) :
    Matrix.toEuclideanLin (A*B) = (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B) := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ _ _ _ _

abbrev sv (A : Matrix m m ℂ) := (Matrix.toEuclideanLin A).singularValues

/-- Normalized trace of the rth power of the absolute value, in singular coordinates. -/
def moment (r : ℝ) (A : Matrix m m ℂ) :=
  (∑ i ∈ range (Fintype.card m), sv A i ^ r) / (Fintype.card m:ℝ)

theorem matrix_moment (A B : Matrix m m ℂ) {r : ℝ} (hr : 0 < r) :
    moment r (A*B) ≤ (∑ i ∈ range (Fintype.card m), sv A i ^ r * sv B i ^ r) /
      (Fintype.card m:ℝ) := by
  unfold moment sv
  rw [compose]
  have h := product_moment (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) hr
  rw [finrank_euclideanSpace] at h
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem matrix_holder (A B : Matrix m m ℂ) {p q r : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (he : 1/p+1/q = 1/r) :
    schatten r (A*B) ≤ schatten p A * schatten q B := by
  rw [matrix_lp,matrix_lp,matrix_lp,compose]
  have h := holder (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) hp hq hr he
  rwa [finrank_euclideanSpace] at h

theorem matrix_mixed (A B : Matrix m m ℂ) {p : ℝ} (hp : 1 ≤ p) :
    schatten p (A*B) ≤ ‖A‖ * schatten p B ∧
    schatten p (A*B) ≤ schatten p A * ‖B‖ ∧ ‖A*B‖ ≤ ‖A‖*‖B‖ := by
  have h := mixed (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) hp
  rw [finrank_euclideanSpace] at h
  refine ⟨?_,?_,norm_mul_le _ _⟩
  · rw [matrix_lp,matrix_sup,matrix_lp,compose]
    exact h.1
  · rw [matrix_lp,matrix_lp,matrix_sup,compose]
    exact h.2

theorem matrix_triangle (A B : Matrix m m ℂ) {p : ℝ} (hp : 1 ≤ p) :
    schatten p (A+B) ≤ schatten p A + schatten p B ∧ ‖A+B‖ ≤ ‖A‖+‖B‖ := by
  refine ⟨?_,norm_add_le _ _⟩
  rw [matrix_lp,matrix_lp,matrix_lp,map_add]
  have h := triangle (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) hp
  rwa [finrank_euclideanSpace] at h

end Paper1.Schatten
