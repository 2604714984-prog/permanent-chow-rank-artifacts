module

public import PermExit1P1.MaskStack

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N D : ℕ}

def forwardBlock (M : LayerOp N D) : Op N :=
  ∑ b : Slice N D, ∑ a : Slice N D,
    M b a • (raiseSet a.val * (raiseSet b.val)ᴴ)

theorem negSign (m n : ℕ) (h : n ≤ m) :
    (-1:ℂ)^(m-n) = (-1:ℂ)^n * (-1:ℂ)^m := by
  nth_rw 2 [← Nat.sub_add_cancel h]
  rw [pow_add]
  have he : (-1:ℂ)^n * (-1:ℂ)^n = 1 := by rw [← mul_pow];simp
  linear_combination -((-1:ℂ)^(m-n)) * he

theorem orderedMasks (M : LayerOp N D) (a b : Slice N D) :
    M b a • (raiseSet a.val * (raiseSet b.val)ᴴ) =
      ∑ R ∈ b.val.powerset, (-1:ℂ)^R.card •
        (reversal M b a • (if R ⊆ a.val then
          (raiseSet (b.val \ R))ᴴ * raiseSet (a.val \ R) else 0)) := by
  rw [orderedPair,Finset.smul_sum]
  have eq : (a.val ∩ b.val).powerset = b.val.powerset.filter (fun R => R ⊆ a.val) := by
    ext R
    simp [subset_inter_iff,and_comm]
  rw [eq,sum_filter]
  refine sum_congr rfl fun R hr => ?_
  by_cases h : R ⊆ a.val
  · have hh : R ⊆ a.val ∩ b.val := subset_inter h (mem_powerset.mp hr)
    rw [ite_eq_left h,ite_eq_left h,negSign _ _ (card_le_card hh),smul_smul,smul_smul,
      reversal,of_apply,inter_comm b.val]
    congr 1
    ring
  simp [h]

def maskEffect (M : LayerOp N D) (x : Board N → ℂ) (i : Fin N) (b : Slice N D)
    (R : Board N) :=
  if i ∈ b.val \ R then
    (-1:ℂ)^R.card • (reflectAt i *ᵥ ((raiseSet ((b.val \ R).erase i))ᴴ *ᵥ
      stackApply (reversal M) (maskedAdd x R) b))
  else 0

theorem orderedStack (M : LayerOp N D) (x : Board N → ℂ) (i : Fin N) :
    comm (forwardBlock M) i *ᵥ x =
      ∑ b ∈ univ.filter (fun b : Slice N D => i ∈ b.val),
        ∑ R ∈ b.val.powerset, maskEffect M x i b R := by
  simp only [comm,forwardBlock,orderedMasks,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,← sum_sub_distrib,← smul_sub,sum_mulVec,smul_mulVec]
  rw [sum_filter]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  have he (R : Board N) : (if i ∈ b.val then maskEffect M x i b R else 0) =
      maskEffect M x i b R := by
    by_cases h : i ∈ b.val <;> simp [h,maskEffect]
  rw [ite_sum_zero]
  refine sum_congr rfl fun R _ => ?_
  rw [he,maskEffect,stackApply,← Finset.smul_sum,Matrix.mulVec_sum,Matrix.mulVec_sum]
  split
  next hi =>
    congr 1
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : R ⊆ a.val
    · simp only [ha,↓reduceIte,commutatorWord,hi,maskedAdd,mulVec_smul]
      simp only [mulVec_mulVec,Matrix.mul_assoc]
    · simp [ha,maskedAdd]
  next hi =>
    rw [Finset.smul_sum]
    refine sum_eq_zero fun a _ => ?_
    by_cases ha : R ⊆ a.val <;> simp [ha,commutatorWord,hi]

theorem maskEffectBound (M : LayerOp N D) (x : Board N → ℂ) (i : Fin N) (b : Slice N D)
    (R : Board N) : energy (maskEffect M x i b R) ≤
      energy (stackApply (reversal M) (maskedAdd x R) b) := by
  unfold maskEffect
  split
  · rw [energySmul,reflectEnergy,norm_pow,norm_neg,norm_one,one_pow,one_pow,one_mul]
    exact deleteEnergy ..
  · rw [energyZero]; exact energyNonneg _

end Perm86.P1
