module

public import PermExit1P1.Coefficient

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {I J : Type} [Fintype I] [Fintype J] {N D : ℕ}

theorem energyNonneg (x : I → ℂ) : 0 ≤ energy x := sum_nonneg fun _ _ => sq_nonneg _

theorem energySmul (z : ℂ) (x : I → ℂ) : energy (z • x) = ‖z‖^2 * energy x := by
  simp [energy,Finset.mul_sum,mul_pow]

theorem energyZero : energy (0 : I → ℂ) = 0 := by simp [energy]

def stackApply (M : Matrix I J ℂ) (y : J → Board N → ℂ) (b : I) :=
  ∑ a, M b a • y a

theorem stackBound (M : Matrix I J ℂ) (y : J → Board N → ℂ) {K : ℝ}
    (hm : ∀ z, energy (M *ᵥ z) ≤ K * energy z) :
    ∑ b, energy (stackApply M y b) ≤ K * ∑ a, energy (y a) := by
  let z (X) (a : J) := y a X
  have e (X b) : stackApply M y b X = (M *ᵥ z X) b := by
    simp only [stackApply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,z]
  simp only [energy,e]
  rw [sum_comm]
  refine (sum_le_sum fun X _ => hm (z X)).trans ?_
  rw [← Finset.mul_sum]
  unfold energy z
  rw [sum_comm]
  
def maskedAdd (x : Board N → ℂ) (R : Board N) (a : Slice N D) :=
  if R ⊆ a.val then raiseSet (a.val \ R) *ᵥ x else 0

theorem maskedEnergy (M : LayerOp N D) (hm : contractive M) (x : Board N → ℂ) :
    ∑ b : Slice N D, ∑ R ∈ b.val.powerset, energy (stackApply (reversal M) (maskedAdd x R) b) ≤
      ((3:ℝ)^D)^2 * (N.choose D * ((2:ℝ)^D * energy x)) := by
  let E (b : Slice N D) (R : Board N) :=
    energy (stackApply (reversal M) (maskedAdd x R) b)
  have h (a : Slice N D) : ∑ R, energy (maskedAdd x R a) ≤ (2:ℝ)^D * energy x := by
    calc
      _ = ∑ R ∈ a.val.powerset, energy (raiseSet (a.val \ R) *ᵥ x) := by
        rw [← sum_subset (subset_univ a.val.powerset)]
        · exact sum_congr rfl fun R hr => by rw [maskedAdd,ite_eq_left (mem_powerset.mp hr)]
        · intro R _ hr
          rw [maskedAdd,ite_eq_right (mt mem_powerset.mpr hr),energyZero]
      _ ≤ ∑ _R ∈ a.val.powerset, energy x := sum_le_sum fun _ _ => raiseEnergy .. 
      _ = _ := by simp [card_powerset,a.property]
  calc
    _ ≤ ∑ b, ∑ R, E b R := sum_le_sum fun b _ =>
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => energyNonneg _
    _ = ∑ R, ∑ b, E b R := sum_comm
    _ ≤ ∑ R, ((3:ℝ)^D)^2 * ∑ a : Slice N D, energy (maskedAdd x R a) :=
      sum_le_sum fun R _ => stackBound _ _ (reverseSchur M hm)
    _ = ((3:ℝ)^D)^2 * ∑ a : Slice N D, ∑ R, energy (maskedAdd x R a) := by
      rw [← Finset.mul_sum,sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa only [sum_const,card_univ,sliceCard,nsmul_eq_mul] using
        sum_le_sum (s := univ) fun a _ => h a) (by positivity)

end Perm86.P1
