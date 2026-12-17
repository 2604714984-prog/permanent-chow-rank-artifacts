module

public import PermExit1P1.Stars

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


variable {N D j : ℕ}

def scaledSpace (s : Fin N → ℝ) (W : Space N D) :=
  W.map (scaling D s).mulVecLin

theorem scaleEntry (s : Fin N → ℝ) (x : Slice N D → ℂ) (a : Slice N D) :
    ((scaling D s).mulVecLin x) a = Real.exp (weight s a.val/2) * x a := by
  simp [scaling,mulVec,dotProduct,diagonal_apply]

theorem scaleInjective (s : Fin N → ℝ) (D : ℕ) :
    Function.Injective (scaling D s).mulVecLin := by
  intro x y e
  ext a
  have h := congrFun e a
  rw [scaleEntry,scaleEntry] at h
  exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') h

theorem scaleProduct (s : Fin N → ℝ) (u : Slice N D → ℂ) (x : Slice N j → ℂ) :
    (scaling (j+D) s).mulVecLin (multiplyBy j u *ᵥ x) =
      multiplyBy j ((scaling D s).mulVecLin u) *ᵥ (scaling j s).mulVecLin x := by
  funext X
  rw [scaleEntry]
  simp only [mulVec,dotProduct,multiplyBy,submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_mul,Finset.mul_sum,scaleEntry]
  refine sum_congr rfl fun Y _ => sum_congr rfl fun A _ => ?_
  rw [raiseSet,of_apply]
  split_ifs with h
  · have e : weight s X.val = weight s A.val + weight s Y.val := by
      unfold weight
      rw [← h.2, add_comm (∑ i ∈ A.val, s i), sum_sdiff h.1]
    rw [e,add_div,Real.exp_add,Complex.ofReal_mul]
    ring
  · simp

theorem productTransport (s : Fin N → ℝ) (W : Space N D) (V : Space N j) :
    scaledSpace s (productSpace W V) = productSpace (scaledSpace s W) (scaledSpace s V) := by
  rw [scaledSpace,productSpace,Submodule.map_span]
  unfold productSpace
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨u,hu,x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,_,⟨x,hx,rfl⟩,(scaleProduct s u x).symm⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨u,hu,x,hx,rfl⟩,scaleProduct s u x⟩

theorem sameProductRanks (s : Fin N → ℝ) (W : Space N D) (V : Space N j) :
    finrank ℂ (productSpace (scaledSpace s W) (scaledSpace s V)) =
    finrank ℂ (productSpace W V) := by
  rw [← productTransport,scaledSpace,← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  exact fun _ _ h => Subtype.ext (scaleInjective s _ h)

theorem traceStars (Q : LayerOp N D) :
    ∑ i, stars Q i = D * Q.trace := by
  unfold stars
  rw [sum_comm,Matrix.trace,Finset.mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_filter,show univ.filter (fun i => i ∈ A.val) = A.val by ext; simp,
    sum_const,nsmul_eq_mul,A.property]
  rfl

namespace RowBasis
variable (E : RowBasis N D)

theorem designRange (s : Fin N → ℝ) :
    (E.design s).mulVecLin.range ≤ scaledSpace s E.matᴴ.mulVecLin.range := by
  rw [design,scaled,conjTranspose_mul,scalingStar]
  rintro _ ⟨x,rfl⟩
  simp only [mulVecLin_apply,← mulVec_mulVec]
  exact ⟨_,⟨_,rfl⟩,rfl⟩

theorem designResolvent (s : Fin N → ℝ) :
    (1+(E.scaled s)ᴴ * E.scaled s) * E.design s = (E.scaled s)ᴴ * E.scaled s := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (E.gramPos s).isUnit
  have e : (1+(E.scaled s)ᴴ * E.scaled s) * (E.scaled s)ᴴ =
      (E.scaled s)ᴴ * E.gram s := by
    rw [gram,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  rw [design,← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.mul_nonsing_inv_cancel_right _ _ hu]

theorem designLe (s : Fin N → ℝ) : E.design s ≤ 1 := by
  let A := 1 + (E.scaled s)ᴴ * E.scaled s
  have ha : A.PosDef := PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self _)
  have h1 : A * (1 - E.design s) = 1 := by
    rw [Matrix.mul_sub,Matrix.mul_one,designResolvent]
    exact add_sub_cancel_right _ _
  have e := congrArg (A⁻¹ * ·) h1
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp ha.isUnit),
    mul_one] at e
  rw [Matrix.le_iff,e]
  exact ha.posSemidef.inv

end RowBasis
end Perm86.P1
