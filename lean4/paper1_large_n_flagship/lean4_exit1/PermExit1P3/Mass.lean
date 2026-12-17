module

public import PermExit1P3.Account
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset

theorem pascalArm (m l : ℕ) :
    (∑ j ∈ sources l, (m+1).choose j) = ∑ j ∈ range (l-1), m.choose j := by
  match l with
  | 0 => simp [sources]
  | 1 => simp [sources]
  | 2 => rw [sourcesStep 0]; simp [sources]
  | k+3 =>
    rw [sourcesStep (k+1),sum_insert (by simp [sources]),pascalArm m (k+1),
      Nat.choose_succ_succ',Nat.add_sub_cancel, show k+3-1=k+2 by omega]
    rw [sum_range_succ,sum_range_succ]
    omega
termination_by l

theorem complementaryMass (m r h : ℕ) (eq : r+h=m+1) (hr : 1 ≤ r) (hh : 1 ≤ h) :
    (∑ j ∈ sources r, (m+1).choose j)+(∑ j ∈ sources h, (m+1).choose j)+
      (m+1).choose r = 2^m := by
  rw [pascalArm,pascalArm]
  have a : (∑ j ∈ range (r+1), m.choose j) =
      (∑ j ∈ range (r-1), m.choose j)+(m+1).choose r := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [sum_range_succ,sum_range_succ,Nat.choose_succ_succ',Nat.succ_sub_one]; omega
  have b : (∑ j ∈ range (h-1), m.choose j) =
      ∑ j ∈ range (h-1), m.choose (r+1+j) := by
    rw [← sum_range_reflect (fun i => m.choose i) (h-1)]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    exact Nat.choose_symm_of_eq_add (by omega)
  have s := sum_range_add (fun j => m.choose j) (r+1) (h-1)
  rw [show r+1+(h-1)=m+1 by omega, Nat.sum_range_choose,a,← b] at s
  omega

theorem massW (n : ℕ) (hn : 3 ≤ n) :
    0 < center n ∧ center n ≤ G n ∧ both n (layer n) + center n = G n := by
  have h : (∑ j ∈ sources (endW n false), n.choose j) +
      (∑ j ∈ sources (endW n true), n.choose j)+center n = G n := by
    have e := complementaryMass (n-1) (n/2) (n-n/2) (by omega) (by omega) (by omega)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n),endW, Bool.false_eq_true,↓reduceIte,center,G] using e
  refine ⟨Nat.choose_pos (by omega),by omega,?_⟩
  unfold both armSum layer
  exact_mod_cast h

end PermExit1P3
