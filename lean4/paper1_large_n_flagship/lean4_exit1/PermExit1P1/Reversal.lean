module

public import PermExit1P1.SliceMoment

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


variable {N d : ℕ}

theorem subsetBinomial (A : Board N) (z : ℂ) :
    ∑ R : Board N, (if R ⊆ A then z^R.card else 0) = (1+z)^A.card := by
  rw [← sum_filter,show univ.filter (fun R => R ⊆ A) = A.powerset by ext; simp]
  simpa only [prod_const] using (prod_one_add (f := fun _ => z) A).symm

theorem subsetMass (A : Board N) :
    ∑ R : Board N, (if R ⊆ A then (2:ℝ)^R.card else 0) = 3^A.card := by
  rw [← sum_filter,show univ.filter (fun R => R ⊆ A) = A.powerset by ext; simp]
  simpa only [prod_const,show (1:ℝ)+2 = 3 by norm_num] using
    (prod_one_add (f := fun _ => (2:ℝ)) A).symm

def maskVector (R : Board N) (x : Slice N d → ℂ) (i : Slice N d) :=
  if R ⊆ i.val then x i else 0

def reversal (M : LayerOp N d) : LayerOp N d :=
  .of fun i j => (-1:ℂ)^(i.val ∩ j.val).card * M i j

theorem reverseApply (M : LayerOp N d) (x : Slice N d → ℂ) (i : Slice N d) :
    (reversal M *ᵥ x) i = ∑ R : Board N,
      if R ⊆ i.val then (-2:ℂ)^R.card * (M *ᵥ maskVector R x) i else 0 := by
  have h : (-1:ℂ) = 1 + -2 := by norm_num
  simp only [mulVec,dotProduct,reversal,of_apply]
  conv_lhs => simp only [h, ← subsetBinomial,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun R _ => ?_
  split_ifs with hi
  · rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [subset_inter_iff,hi,true_and,maskVector]
    split <;> ring
  · exact sum_eq_zero fun j _ => by simp [subset_inter_iff,hi]

theorem reverseRow (M : LayerOp N d) (x : Slice N d → ℂ) (i : Slice N d) :
    ‖(reversal M *ᵥ x) i‖^2 ≤ (3:ℝ)^d *
      ∑ R : Board N, (2:ℝ)^R.card * ‖(M *ᵥ maskVector R x) i‖^2 := by
  have he := subsetMass i.val
  rw [i.property] at he
  rw [reverseApply,← he]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro R _
    split <;> positivity
  · intro R _
    positivity
  intro R _
  split_ifs
  · rw [norm_mul,norm_pow,norm_neg,Complex.norm_ofNat]
    exact le_of_eq (by ring)
  simp

theorem reverseSchur (M : LayerOp N d) (hm : contractive M) (x : Slice N d → ℂ) :
    energy (reversal M *ᵥ x) ≤ ((3:ℝ)^d)^2 * energy x := by
  refine (sum_le_sum (fun i _ => reverseRow M x i)).trans ?_
  rw [← Finset.mul_sum,sum_comm,pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [← Finset.mul_sum]
  refine (sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left (hm (maskVector R x))
    (by positivity : 0 ≤ (2:ℝ)^R.card))).trans ?_
  unfold energy
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => le_of_eq ?_
  have e := subsetMass i.val
  rw [i.property] at e
  rw [← e,Finset.sum_mul]
  refine sum_congr rfl fun R _ => ?_
  unfold maskVector
  split <;> simp

theorem orderedPair (a b : Board N) :
    raiseSet a * (raiseSet b)ᴴ =
      ∑ R ∈ (a ∩ b).powerset, (-1:ℂ)^((a ∩ b).card-R.card) •
        ((raiseSet (b \ R))ᴴ * raiseSet (a \ R)) := by
  ext X Y
  rw [factorForward]
  have e (i) : occ X i = 1 + (-1)*(1-occ X i) := by ring
  conv_lhs => rhs; arg 2; ext i; rw [e]
  rw [prod_add,mul_sum,Matrix.sum_apply]
  refine sum_congr rfl fun R hR => ?_
  have h := mem_powerset.mp hR
  have h1 : (a \ R) \ (b \ R) = a \ b := by
    ext i
    have := @h i
    simp only [mem_sdiff,mem_inter] at *
    tauto
  have h2 : (b \ R) \ (a \ R) = b \ a := by
    ext i
    have := @h i
    simp only [mem_sdiff,mem_inter] at *
    tauto
  have h3 : (a \ R) ∩ (b \ R) = (a ∩ b) \ R := by ext; simp; tauto
  rw [Matrix.smul_apply,smul_eq_mul,factorBackward,h3,prod_mul_distrib,prod_const,
    prod_const,one_pow,card_sdiff_of_subset h]
  unfold exchange
  rw [h1,h2]
  ring

end Perm86.P1
