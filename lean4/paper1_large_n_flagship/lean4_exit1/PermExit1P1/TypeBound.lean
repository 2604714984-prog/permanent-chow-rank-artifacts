module
public import PermExit1P1.TypeForm

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D u v : ℕ} {p l : ℝ}

theorem blockBound (hp : 2 ≤ p) (Q : LayerOp N D) (hq : contractive Q) (C : Board N) :
    LBound p (2^(u+u) * pairScale u v p N) (wordSum (blockMatrix Q C u v)) := by
  have he (R : Slice N v) : blockMatrix Q C u v R =
      (cutWeight N u:ℂ) • ∑ a, colorMatrix Q C a u v R := by
    by_cases h : Disjoint C R.val
    · simp only [blockMatrix,colorMatrix,ite_eq_left h,cutAverage]
    simp [blockMatrix,colorMatrix,h]
  have ht (e) : wordSum (blockMatrix Q C u v) e =
      (cutWeight N u:ℂ) * ∑ a, wordSum (colorMatrix Q C a u v) e := by
    simp only [wordSum,he,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,
      Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [sum_comm (s := (univ : Finset (Bits N)))]
    refine sum_congr rfl fun R _ => ?_
    rw [sum_comm (s := (univ : Finset (Bits N)))]
    exact sum_congr rfl fun I _ => sum_comm
  have t := (boundSum (by linarith : 1 ≤ p) univ _ _
    (fun a _ => colorBound (u := u) (v := v) hp Q hq C a)).scale (cutWeight N u:ℂ)
  rw [funext ht]
  refine t.inc (by linarith) (le_of_eq ?_)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold cutWeight; positivity),
    sum_const,card_univ,nsmul_eq_mul,← mul_assoc,cutWeight,
    div_mul_cancel₀ _ (by exact_mod_cast (Fintype.card_pos (α := Bits N)).ne')]

def typeCost (u v : ℕ) : ℝ :=
  2^(u+u) * ((v:ℝ)^v * (u:ℝ)^u * (4^v * 4^u * 4^u)) * 8^(u+v)

theorem typeCostNonneg (u v : ℕ) : 0 ≤ typeCost u v := by unfold typeCost; positivity

theorem typeBound (hn : 0 < N) (hl : 4 < l) (h : u+v ≤ D)
    (Q : LayerOp N D) (hq : contractive Q) :
    LBound (4*l) (typeCost u v * (N:ℝ)^D * beta N l^(u+v)) (typeForm Q u v) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hl' : 0 < l := by linarith
  have t := boundSum (by linarith : 1 ≤ 4*l) univ _ _
    (fun C (_ : C ∈ (univ : Finset (Slice N (D-(u+v))))) =>
      blockBound (u := u) (v := v) (by linarith : 2 ≤ 4*l) Q hq C.val)
  refine t.inc (by linarith) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,sliceCard]
  have hc : (N.choose (D-(u+v)):ℝ) ≤ (N:ℝ)^(D-(u+v)) := by
    exact_mod_cast Nat.choose_le_pow _ _
  refine (mul_le_mul_of_nonneg_right hc (by unfold pairScale chaosScale; positivity)).trans
    (le_of_eq ?_)
  have hb : (N:ℝ) * beta N l = √l * √N := by
    rw [beta,Real.sqrt_div hl'.le]
    have h1 : 0 < √(N:ℝ) := by positivity
    field_simp
    rw [sq_sqrt hp.le]
  have he : (N:ℝ)^D * beta N l^(u+v) =
      (N:ℝ)^(D-(u+v)) * (√l * √N)^(u+v) := by
    rw [← hb,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel h]
  rw [mul_assoc (typeCost u v),he,pairScale,chaosScale,chaosScale,typeCost,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  simp only [show (8:ℝ) = 4*2 by norm_num,mul_pow,pow_add]
  ring

end Perm86.P1
