module
public import PermExit1P1.RowPrice

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j n : ℕ} {c l : ℝ}

theorem measuredVec (hn : 0 < N) (hl : 4 < l) {B : ℝ} (hB : 0 ≤ B)
    (G : Fin N → Signs N → ℂ) (h : VecBound l B (fun e i => G i e)) :
    exchangeCost hn l G ≤ B*N*(4+16*exp 1) := by
  have hp : 0 < l := by linarith
  have hj : magnitudeLp l (jointValue G) ≤ B*jointCost N l := by
    have ht : LBound l (B*jointCost N l) (fun e => (jointValue G e:ℂ)) := by
      simp only [LBound,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (jointPos G _)]
      exact h.2
    simpa only [magnitudeLp,signLp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (jointPos G _)]
      using ht.lp hp
  have hr : rowMax hn l G ≤ B*(4*√l) :=
    sup'_le _ _ (fun i _ => LBound.lp (f := G i) (h.1 i) hp)
  rw [exchangeCost,max_le_iff,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · refine (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg N)).trans ?_
    rw [show B*(4*√l)*N = B*N*4*√l by ring]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  refine (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg N)).trans ?_
  rw [jointCost,show B*(16*exp 1*(√(√N)+√l))*N = B*N*(16*exp 1)*(√(√N)+√l) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)) (by positivity)) (by positivity)

namespace SpectralData
variable (S : SpectralData N D j c)

theorem rowUniform (hn : 0 < N) (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N)
    (hN : N ≤ 2*n) (hl : 4 < l) (hlog : log n ≤ l) :
    exchangeCost hn l S.actualG ≤ rowPrice D c * alpha N j l := by
  obtain ⟨hm,hr,h1,h2⟩ := S.models lo hi
  have hk : 0 < matrixPrice D c := mul_pos (by norm_num) (gainPos D S.positive)
  let B := (1+2*exp 2)*matrixPrice D c*alpha N j l/N
  have hB : 0 ≤ B := by unfold B alpha beta; positivity
  have aux (M : SquareMatrix N) (A : Bits N → SquareMatrix N)
      (h : ‖M‖ ≤ matrixPrice D c) (ha : RowModel D (delta N j) M S.modelRandom A) :
      VecBound l B (fun e : Bits N × Bits N => A e.1 *ᵥ signsVector e.2) :=
    (part1_3 (u := 1) (v := 0) (by decide) M _ A hk h hr ha (deltaPos j hn).le
      hn hN hl.le hlog).2.2.2
  have t := (aux _ _ hm h1).plus (aux 0 _ (by rw [norm_zero];exact hk.le) h2) (by linarith)
  have h : VecBound l (B+B)
      (fun e : Bits N × Bits N => S.actualMat e.1 *ᵥ signsVector e.2) := by
    simp only [actualMat,add_mulVec]
    exact t
  refine (measuredVec hn hl (by positivity : 0 ≤ 4*(B+B)) S.actualG
    (delBound (by linarith) S.actualMat h)).trans (le_of_eq ?_)
  unfold B rowPrice
  field_simp
  ring

end SpectralData

end Perm86.P1
