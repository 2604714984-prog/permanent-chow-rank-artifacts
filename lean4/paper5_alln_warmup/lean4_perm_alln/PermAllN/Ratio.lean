module
public import PermAllN.Values
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Vandermonde

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

open Nat (centralBinom)

theorem two_totals (n : ℕ) :
    total n 0 (n+1) + total n 1 (n+1) = centralBinom n := by
  have split (j : ℕ) :
      (∑ i ∈ Finset.range j, n.choose (0+2*i)^2) +
      (∑ i ∈ Finset.range j, n.choose (1+2*i)^2) =
      ∑ i ∈ Finset.range (2*j), n.choose i ^ 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2*(j+1) = 2*j+1+1 by omega, sum_range_succ, sum_range_succ,
        sum_range_succ _ (2*j+1),sum_range_succ _ (2*j),← ih,add_comm 1 (2*j)]
      simp only [Nat.zero_add]
      omega
  unfold total
  rw [split, Nat.centralBinom_eq_two_mul_choose,← Nat.sum_range_choose_sq]
  symm
  exact sum_subset (range_mono (by omega)) fun i _ hi => by
    rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega),zero_pow (by decide : 2 ≠ 0)]

theorem combined (n : ℕ) (hn : 2 ≤ n) :
    centralBinom n ≤ 2 * Dn n * n.choose (n/2) := by
  have key (e : ℕ) (he : e ≤ n) (h : bound n e ≤ Dn n) :
      total n e (n+1) ≤ Dn n * n.choose (n/2) := by
    have hp : 0 < peak n e := (Nat.choose_pos he).trans_le (by simpa using le_peak n e 0)
    have hmax : peak n e ≤ n.choose (n/2) :=
      Finset.sup_le fun _ _ => Nat.choose_le_middle _ _
    rw [mul_comm]
    exact ((ceilDiv_le_iff_le_mul hp).mp h).trans (Nat.mul_le_mul_right _ hmax)
  rw [← two_totals,mul_assoc,two_mul]
  exact Nat.add_le_add (key 0 (by omega) (le_max_left ..)) (key 1 (by omega) (le_max_right ..))

/-- Squaring the central recurrence leaves a positive remainder of 4 C². -/
theorem central_step (i : ℕ) :
    16 * (i * centralBinom i ^ 2) ≤ (i+1) * centralBinom (i+1) ^ 2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < i+1 by omega)
  calc
    _ ≤ (i+1) * (16 * (i * centralBinom i ^ 2)) + 4 * centralBinom i ^ 2 :=
      Nat.le_add_right _ _
    _ = (2 * (2*i+1) * centralBinom i)^2 := by ring
    _ = _ := by rw [← Nat.succ_mul_centralBinom_succ]; ring

theorem central_interval (s n : ℕ) (hs : s ≤ n) :
    s * (4^(n-s) * centralBinom s)^2 ≤ n * centralBinom n ^ 2 := by
  induction n, hs using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    apply le_trans _ (central_step n)
    rw [show n+1-s = n-s+1 by omega,pow_succ]
    calc
      _ = 16 * (s * (4^(n-s) * centralBinom s)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ih

theorem middle_identity (n : ℕ) :
    4^(n-(n+1)/2) * centralBinom ((n+1)/2) = 2^n * n.choose (n/2) := by
  obtain ⟨r,hr | hr⟩ : ∃ r : ℕ, n = 2*r ∨ n = 2*r+1 := ⟨n/2,by omega⟩
  · subst n
    rw [show (2*r+1)/2 = r by omega, show 2*r-r = r by omega,show 2*r/2 = r by omega,
      pow_mul,Nat.centralBinom_eq_two_mul_choose]
    rfl
  · subst n
    rw [show (2*r+1+1)/2 = r+1 by omega,show 2*r+1-(r+1) = r by omega,
      show (2*r+1)/2 = r by omega, Nat.centralBinom_eq_two_mul_choose,
      show 2*(r+1) = 2*r+1+1 by omega, Nat.choose_succ_succ', Nat.choose_symm_half,
      pow_succ,pow_mul]
    ring

theorem scaled_square (n : ℕ) (hn : 2 ≤ n) :
    ((n+1)/2) * G n ^ 2 ≤ n * Dn n ^ 2 := by
  have h := central_interval ((n+1)/2) n (by omega)
  rw [middle_identity] at h
  have h' := h.trans (Nat.mul_le_mul_left n (Nat.pow_le_pow_left (combined n hn) 2))
  have hp := Nat.choose_pos (show n/2 ≤ n by omega)
  have hg : 2^n = 2 * G n := by
    unfold G
    conv_lhs => rw [show n = n-1+1 by omega,pow_succ']
  rw [hg] at h'
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*n.choose (n/2))^2 by positivity)
  convert h' using 1 <;> ring

theorem Dn_square (n : ℕ) (hn : 2 ≤ n) : G n ^ 2 ≤ 2 * Dn n ^ 2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  calc
    _ ≤ 2 * (((n+1)/2) * G n ^ 2) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 * (n * Dn n ^ 2) := Nat.mul_le_mul_left _ (scaled_square n hn)
    _ = _ := by ring

theorem Dn_rational (n : ℕ) (hn : 2 ≤ n) : 70 * G n ≤ 99 * Dn n := by
  have h := Nat.mul_le_mul_left 4900 (Dn_square n hn)
  by_contra! he
  have ht := Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)
  rw [mul_pow, mul_pow] at ht
  norm_num at ht
  omega

end PermAllN
