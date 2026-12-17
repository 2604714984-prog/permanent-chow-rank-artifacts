module

public import PermExit1P1.Weight

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N j : ℕ} {P B : LayerOp N j} {p : ℝ}

theorem rowSub (P B : LayerOp N j) (p : ℝ) (i : Fin N) (G : Signs N → ℂ) :
    rowTrace (P-B) p i G = rowTrace P p i G - rowTrace B p i G := by
  simp only [rowTrace,weightSub,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

theorem markProj (j : ℕ) (i : Fin N) : Projector (mark j i) := markProjection i

theorem rowMixed (hp : Projector P) (i : Fin N)
    {G : Signs N → ℂ} (hg : ∀ e, G (siteFlip i e) = G e) :
    rowTrace (mixed P (mark j i)) p i G = rowTrace P p i G := by
  let B := mark j i
  have hb : Projector B := markProj _ _
  obtain ⟨hX,_,e,_⟩ := pureSpec hp hb
  obtain ⟨hY,_,f,_⟩ := pureSpec hp hb.compl
  have h1 : B*purePart P B = purePart P B*B := e.trans (rightFix hb hX e).symm
  have f' := rightFix hb.compl hY f
  rw [sub_mul,one_mul] at f
  rw [mul_sub,mul_one] at f'
  have h2 : B*purePart P (1-B) = purePart P (1-B)*B :=
    (sub_eq_self.mp f).trans (sub_eq_self.mp f').symm
  rw [mixed,rowSub,rowSub,pureVanish h1 hg,pureVanish h2 hg,sub_zero,sub_zero]

def mixWeight (P : LayerOp N j) (p : ℝ) (i : Fin N) := weightAt (mixed P (mark j i)) p
def siteFraction (P : LayerOp N j) (i : Fin N) :=
  (mixRank P (mark j i):ℝ)/N.choose j

theorem mixWeightSpec (hp : Projector P) (h : p ∈ Set.Icc (0:ℝ) 1) (i : Fin N) :
    (∑ e, mixWeight P p i e) = siteFraction P i ∧
    ∀ e, 0 ≤ mixWeight P p i e ∧ mixWeight P p i e ≤ weightAt P p e := by
  have hb := markProj j i
  obtain ⟨hu,hr⟩ := mixedSpec hp hb
  refine ⟨?_,fun e => ⟨weightPositive hu h e,?_⟩⟩
  · rw [mixWeight,weightTotal hu]
    change ((mixed P (mark j i)).rank:ℝ)/_ = _
    rw [hr];rfl
  · rw [mixWeight,mixed,weightSub,weightSub]
    linarith [weightPositive (pureSpec hp hb).1 h e,weightPositive (pureSpec hp hb.compl).1 h e]

theorem exchangeCharge (hp : Projector P) (h : p ∈ Set.Icc (0:ℝ) 1) (i : Fin N)
    {G : Signs N → ℂ} (hg : ∀ e, G (siteFlip i e) = G e) :
    ‖rowTrace P p i G‖ ≤ 4 * ∑ e, mixWeight P p i e * ‖G e‖ := by
  rw [← rowMixed hp i hg,rowTrace,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
  have he := ((mixWeightSpec hp h i).2 e).1
  unfold mixWeight at *
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he,
    ← mul_assoc,mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (addMagnitude i e) he)
    (norm_nonneg _)

end Perm86.P1
