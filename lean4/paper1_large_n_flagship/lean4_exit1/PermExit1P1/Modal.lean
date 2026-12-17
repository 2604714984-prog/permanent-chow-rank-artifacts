module

public import PermExit1P1.Transfer
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


def binTerm (N k : ℕ) (p : ℝ) := (N.choose k : ℝ)*p^k*(1-p)^(N-k)

variable {N q : ℕ} {p : ℝ}

theorem binStep {k : ℕ} (hk : k < N) (p : ℝ) :
    binTerm N (k+1) p - binTerm N k p =
      ((N.choose k : ℝ) * p^k * (1-p)^(N-(k+1)) / (k+1)) *
        (((N:ℝ)+1)*p-(k+1)) := by
  have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq N k)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hk.le] at e
  unfold binTerm
  rw [show N-k = N-(k+1)+1 by omega,pow_succ (1-p),pow_succ p]
  field_simp
  linear_combination p * p^k * (1-p)^(N-(k+1)) * e

theorem modalBound (hq : q ≤ N) (hp : p ∈ Set.Icc (0:ℝ) 1) (he : (N:ℝ)*p = q) :
    1 ≤ ((N:ℝ)+1)*binTerm N q p := by
  have h0 := hp.1
  have h1 := sub_nonneg.mpr hp.2
  have left (k : ℕ) (hk : k ≤ q) : binTerm N k p ≤ binTerm N q p := by
    induction hk using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih =>
      apply le_trans _ ih
      rw [← sub_nonneg,binStep (by omega : k < N)]
      apply mul_nonneg (by positivity)
      have : (k:ℝ)+1 ≤ q := by exact_mod_cast hk
      linarith
  have right (k : ℕ) (hk : q ≤ k) (hN : k ≤ N) : binTerm N k p ≤ binTerm N q p := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      apply le_trans _ (ih (by omega))
      rw [← sub_nonpos,binStep (by omega : k < N)]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      have : (q:ℝ) ≤ k := by exact_mod_cast hk
      linarith [hp.2]
  calc
    1 = (p + (1-p))^N := by simp
    _ = ∑ k ∈ range (N+1), binTerm N k p := by
      rw [add_pow]
      exact sum_congr rfl fun k _ => by unfold binTerm; ring
    _ ≤ ∑ _k ∈ range (N+1), binTerm N q p := by
      refine sum_le_sum fun k hk => ?_
      rcases le_total k q with h|h
      · exact left k h
      exact right k h (mem_range_succ_iff.mp hk)
    _ = _ := by simp

def diagWeight (d : Fin N → Bool → ℝ) (X : Board N) :=
  (∏ i ∈ X, d i true) * (∏ i ∈ univ \ X, d i false)

theorem modalTrace (hq : q ≤ N) (hp : p ∈ Set.Icc (0:ℝ) 1) (he : (N:ℝ)*p = q)
    (d : Fin N → Bool → ℝ) (hd : ∀ i b, 0 ≤ d i b)
    (hm : ∀ i, p*d i true+(1-p)*d i false = 1) :
    (∑ X : Slice N q, diagWeight d X.val) / N.choose q ≤ N+1 := by
  let f (X : Board N) := (∏ i ∈ X, p*d i true) * (∏ i ∈ univ \ X, (1-p)*d i false)
  have h0 := hp.1
  have h1 := sub_nonneg.mpr hp.2
  have bound : ∑ X : Slice N q, f X.val ≤ 1 := by
    have hsum : ∑ X, f X = 1 := by
      unfold f
      rw [← powerset_univ, ← Finset.prod_add]
      exact prod_eq_one fun i _ => hm i
    rw [← hsum,← Fintype.sum_subtype_add_sum_subtype (fun X : Board N => X.card = q)]
    exact le_add_of_nonneg_right (sum_nonneg fun X _ =>
      mul_nonneg (prod_nonneg fun i _ => mul_nonneg h0 (hd ..))
        (prod_nonneg fun i _ => mul_nonneg h1 (hd ..)))
  have hq' : (0:ℝ) < N.choose q := by exact_mod_cast Nat.choose_pos hq
  have hw : 0 ≤ ∑ X : Slice N q, diagWeight d X.val :=
    sum_nonneg fun X _ => mul_nonneg (prod_nonneg fun _ _ => hd ..)
      (prod_nonneg fun _ _ => hd ..)
  have key : binTerm N q p * ((∑ X : Slice N q, diagWeight d X.val) / N.choose q) ≤ 1 := by
    apply le_trans _ bound
    rw [div_eq_mul_inv, ← mul_assoc,mul_sum,sum_mul]
    refine sum_le_sum fun X _ => le_of_eq ?_
    unfold binTerm diagWeight f
    rw [prod_mul_distrib,prod_mul_distrib (s := univ \ X.val),prod_const,prod_const,
      card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,X.property]
    field_simp
  have h := mul_le_mul_of_nonneg_right (modalBound hq hp he) (div_nonneg hw hq'.le)
  rw [one_mul,mul_assoc] at h
  exact h.trans (by simpa using mul_le_mul_of_nonneg_left key (show 0 ≤ (N:ℝ)+1 by positivity))

end Perm86.P1
