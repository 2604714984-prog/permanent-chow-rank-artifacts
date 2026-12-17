module

public import PermExit1P1.Reduction

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N j : ℕ} {P B : LayerOp N j}

def Projector (P : LayerOp N j) := Pᴴ = P ∧ P*P = P

theorem orthogonalExists (V : Space N j) :
    ∃ P : LayerOp N j, Projector P ∧ P.mulVecLin.range = V := by
  obtain ⟨W,hw⟩ := V.exists_isCompl
  let A := LinearMap.toMatrix' (V.projection W hw)
  let T := A*Aᴴ
  have hT : T.PosSemidef := posSemidef_self_mul_conjTranspose _
  have hr : T.mulVecLin.range = A.mulVecLin.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [show T = A*Aᴴ from rfl,mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · exact (rank_self_mul_conjTranspose A).symm.le
  have hA : A.mulVecLin.range = V := by
    change (Matrix.toLin' (LinearMap.toMatrix' _)).range = _
    rw [Matrix.toLin'_toMatrix',Submodule.range_projection]
  let P := 1 - kernelPart hT
  have h := kernelLaws hT
  refine ⟨P,⟨by unfold P;rw [conjTranspose_sub,conjTranspose_one,h.1.1.eq],
    complementIdem h.2.2.2.1⟩,?_⟩
  apply le_antisymm
  · have he : P = T*supportInv hT := by unfold P kernelPart;rw [sub_sub_cancel]
    rw [he,mulVecLin_mul,← hA,← hr]
    exact LinearMap.range_comp_le_range _ _
  · have he : P*T = T := by unfold P;rw [sub_mul,one_mul,h.2.1,sub_zero]
    rw [← hA,← hr,← he,mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

def ortho (V : Space N j) := (orthogonalExists V).choose

theorem orthoSpec (V : Space N j) :
    Projector (ortho V) ∧ (ortho V).mulVecLin.range = V :=
  (orthogonalExists V).choose_spec

theorem leftFix (hp : P*P = P) (h : B.mulVecLin.range ≤ P.mulVecLin.range) :
    P*B = B := by
  apply Matrix.toLin'.injective
  change (P*B).mulVecLin = B.mulVecLin
  rw [mulVecLin_mul]
  refine LinearMap.ext fun x => ?_
  obtain ⟨y,hy⟩ := h (show B.mulVecLin x ∈ B.mulVecLin.range from ⟨x,rfl⟩)
  rw [LinearMap.comp_apply,← hy,← LinearMap.comp_apply,← mulVecLin_mul,hp]

theorem rightFix (hp : Projector P) (hb : Projector B) (h : P*B = B) :
    B*P = B := by
  simpa only [conjTranspose_mul,hp.1,hb.1] using congrArg Matrix.conjTranspose h

theorem projectPositive (hp : Projector P) : P.PosSemidef := by
  simpa only [hp.1,hp.2] using posSemidef_conjTranspose_mul_self P

end Perm86.P1
