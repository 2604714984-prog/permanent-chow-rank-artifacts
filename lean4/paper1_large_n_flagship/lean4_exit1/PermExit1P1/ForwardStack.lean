module

public import PermExit1P1.MaskOrder

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N D : ℕ}

def siteCost (D : ℕ) := (D:ℝ)^2 * ((2:ℝ)^D)^2 * ((3:ℝ)^D)^2

theorem forwardStack (hd : D ≤ N) (hn : 0 < N) (M : LayerOp N D)
    (hm : contractive M) (x : Board N → ℂ) :
    ∑ i, energy (comm (forwardBlock M) i *ᵥ x) ≤
      siteCost D * (N.choose D:ℝ)^2 * energy x / N := by
  let y (b : Slice N D) := ∑ R ∈ b.val.powerset,
    energy (stackApply (reversal M) (maskedAdd x R) b)
  let L := ((N-1).choose (N-D):ℝ)
  have e (i : Fin N) :
      ((univ.filter (fun b : Slice N D => i ∈ b.val)).card:ℝ) = L := by
    simpa only [singleton_subset_iff,card_singleton,sum_boole] using
      overCount ({i} : Board N) D hd
  have el : L*N = (N.choose D:ℝ)*D := by
    have h := Nat.choose_mul_succ_eq (N-1) (N-D)
    rw [Nat.sub_add_cancel hn, Nat.sub_sub_self hd, Nat.choose_symm hd] at h
    unfold L
    exact_mod_cast h
  calc
    _ ≤ ∑ i : Fin N, L * ∑ b ∈ univ.filter (fun b : Slice N D => i ∈ b.val),
        (2:ℝ)^D*y b := by
      refine sum_le_sum fun i _ => ?_
      rw [orderedStack,← e i]
      refine (energySum _ _).trans (mul_le_mul_of_nonneg_left
        (sum_le_sum fun b _ => ?_) (by positivity))
      refine (energySum _ _).trans ?_
      rw [card_powerset,b.property,Nat.cast_pow,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun R _ => maskEffectBound ..) (by positivity)
    _ = L*D*((2:ℝ)^D*∑ b, y b) := by
      simp only [sum_filter]
      rw [← Finset.mul_sum,sum_comm,mul_assoc,Finset.mul_sum (a := (2:ℝ)^D),
        Finset.mul_sum (a := (D:ℝ))]
      congr 1
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_filter,show univ.filter (fun i => i ∈ b.val) = b.val by ext; simp,
        sum_const,nsmul_eq_mul,b.property]
    _ ≤ L*D*((2:ℝ)^D*(((3:ℝ)^D)^2 * (N.choose D * ((2:ℝ)^D * energy x)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (maskedEnergy M hm x) (by positivity)) (by unfold L; positivity)
    _ = _ := by
      rw [eq_div_iff (by positivity : (N:ℝ) ≠ 0)]
      unfold siteCost
      linear_combination (D:ℝ) * (2:ℝ)^D * ((3:ℝ)^D)^2 *
        (N.choose D:ℝ) * (2:ℝ)^D * energy x * el

end Perm86.P1
