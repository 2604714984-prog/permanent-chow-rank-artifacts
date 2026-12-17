module

public import PermExit1P1.EqualStars

public import PermExit1P1.Stack
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


variable {N j : ℕ} {P B : LayerOp N j}

theorem projectionTrace (h : P*P = P) : P.trace = (P.rank:ℂ) := by
  have he : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P ∘ₗ Matrix.toLin' P = _
    rw [← Matrix.toLin'_mul,h]
  rw [← Matrix.trace_toLin'_eq]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he).trace

theorem projectionComplement (h : P*P = P) :
    P.mulVecLin.ker = (1-P).mulVecLin.range := by
  ext x
  constructor
  · intro hx
    refine ⟨x,?_⟩
    rw [mulVecLin_apply,sub_mulVec,one_mulVec,show P *ᵥ x = 0 from hx,sub_zero]
  rintro ⟨y,rfl⟩
  rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,mul_sub,mul_one,h,
    sub_self,zero_mulVec]

theorem projectionRanks (h : P*P = P) (B : LayerOp N j) :
    (P*B).rank + finrank ℂ (B.mulVecLin.range ⊓ (1-P).mulVecLin.range : Space N j) =
    B.rank := by
  have e := P.mulVecLin.rank_map_add_rank_inf_ker B.mulVecLin.range
  rw [← LinearMap.range_comp,← mulVecLin_mul,projectionComplement h] at e
  rw [← finrank_eq_rank,← finrank_eq_rank,← finrank_eq_rank] at e
  exact_mod_cast e

theorem complementIdem (h : P*P = P) : (1-P)*(1-P) = 1-P := by
  rw [sub_mul,one_mul,mul_sub,mul_one,h,sub_self,sub_zero]

theorem rankSplit (h : P*P = P) : P.rank + (1-P).rank = N.choose j := by
  have e := P.mulVecLin.finrank_range_add_finrank_ker
  rw [projectionComplement h,finrank_pi,sliceCard] at e
  exact e

def mixRank (P B : LayerOp N j) : ℕ := (B*P).rank + ((1-B)*P).rank - P.rank

theorem mixComplement (hp : P*P = P) (ph : Pᴴ = P) (hb : B*B = B) (bh : Bᴴ = B) :
    mixRank (1-P) B = mixRank P B := by
  have a := projectionRanks hp B
  have b := projectionRanks hp (1-B)
  have d := projectionRanks hb (1-P)
  have e := projectionRanks (complementIdem hb) (1-P)
  rw [inf_comm,← rank_conjTranspose (P*B), conjTranspose_mul,ph,bh] at a
  rw [inf_comm,← rank_conjTranspose (P*(1-B)),conjTranspose_mul,ph,conjTranspose_sub,
    conjTranspose_one,bh] at b
  rw [sub_sub_cancel] at e
  unfold mixRank
  have h1 := rankSplit hp
  have h2 := rankSplit hb
  omega

theorem markProjection (i : Fin N) :
    (mark j i)ᴴ = mark j i ∧ mark j i * mark j i = mark j i := by
  rw [mark,diagonal_conjTranspose,diagonal_mul_diagonal]
  constructor <;> congr 1 <;> funext X <;> simp [Pi.star_apply]

def meanMix (P : LayerOp N j) : ℝ :=
  (∑ i, (mixRank P (mark j i):ℝ)) / (N*N.choose j:ℝ)

theorem meanMixComplement (hp : P*P = P) (ph : Pᴴ = P) : meanMix (1-P) = meanMix P := by
  unfold meanMix
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [mixComplement hp ph (markProjection i).2 (markProjection i).1]

end Perm86.P1
