module

public import PermExit1P1.Pure

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N j : ℕ} {P B : LayerOp N j}

def purePart (P B : LayerOp N j) := ortho (P.mulVecLin.range ⊓ B.mulVecLin.range)
def mixed (P B : LayerOp N j) := P - purePart P B - purePart P (1-B)

theorem Projector.compl (h : Projector P) : Projector (1-P) :=
  ⟨by rw [conjTranspose_sub,conjTranspose_one,h.1],complementIdem h.2⟩

theorem pureSpec (hp : Projector P) (hb : Projector B) :
    Projector (purePart P B) ∧ P*purePart P B = purePart P B ∧ B*purePart P B = purePart P B ∧
    (purePart P B).rank = finrank ℂ (P.mulVecLin.range ⊓ B.mulVecLin.range : Space N j) := by
  have h := orthoSpec (P.mulVecLin.range ⊓ B.mulVecLin.range)
  exact ⟨h.1,leftFix hp.2 (le_trans h.2.le inf_le_left),leftFix hb.2
    (le_trans h.2.le inf_le_right),congrArg (fun V : Space N j => finrank ℂ V) h.2⟩

theorem mixedSpec (hp : Projector P) (hb : Projector B) :
    Projector (mixed P B) ∧ (mixed P B).rank = mixRank P B := by
  obtain ⟨hX,pX,bX,rX⟩ := pureSpec hp hb
  obtain ⟨hY,pY,bY,rY⟩ := pureSpec hp hb.compl
  have Xp := rightFix hp hX pX
  have Yp := rightFix hp hY pY
  have Xb := rightFix hb hX bX
  have b0 : B*purePart P (1-B) = 0 := by
    rw [sub_mul,one_mul] at bY
    exact sub_eq_self.mp bY
  have e : purePart P B*purePart P (1-B) = 0 := by rw [← Xb,Matrix.mul_assoc,b0,mul_zero]
  have e' : purePart P (1-B)*purePart P B = 0 := by
    simpa only [conjTranspose_mul,hX.1,hY.1,conjTranspose_zero] using congrArg Matrix.conjTranspose e
  have hm : Projector (mixed P B) := by
    constructor
    · simp only [mixed,conjTranspose_sub,hp.1,hX.1,hY.1]
    simp only [mixed,sub_mul,mul_sub,e,e',pX,pY,Xp,Yp,hp.2,hX.2,hY.2]
    abel
  refine ⟨hm,?_⟩
  have he : mixed P B + purePart P (1-B) + purePart P B = P := by simp [mixed]
  have ht := congrArg Matrix.trace he
  rw [trace_add,trace_add,projectionTrace hm.2,projectionTrace hp.2,
    projectionTrace hY.2,projectionTrace hX.2] at ht
  have hnat : (mixed P B).rank + (purePart P (1-B)).rank + (purePart P B).rank = P.rank :=
    by exact_mod_cast ht
  have h1 := projectionRanks hb.2 P
  have h2 := projectionRanks hb.compl.2 P
  rw [sub_sub_cancel] at h2
  unfold mixRank
  omega

end Perm86.P1
