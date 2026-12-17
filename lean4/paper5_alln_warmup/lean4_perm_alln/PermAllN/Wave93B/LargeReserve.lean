module
public import PermAllN.Wave93B.Accounts

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Sparse
open Clifford
set_option maxHeartbeats 1600000


open Nat (centralBinom)

def cheap (n : ℕ) := ∑ i ∈ Finset.range 5, n.choose i ^ 2

theorem cheap_step (hn : 16≤n) : cheap (n+1) ≤ 3 * cheap n := by
  unfold cheap
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  have he := Nat.choose_mul_succ_eq n i
  have hh : 3 * (n+1).choose i ≤ 4 * n.choose i := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<n+1 by omega)
    rw [mul_assoc 4,he]
    have := Nat.mul_le_mul_left ((n+1).choose i) (show 3*(n+1)≤4*(n+1-i) by omega)
    linarith only [this]
  have hh' := Nat.pow_le_pow_left hh 2
  rw [mul_pow,mul_pow] at hh'
  norm_num at hh'
  omega

theorem cheap_total (hn : 16≤n) : 100 * cheap n ≤ centralBinom n := by
  induction n,hn using Nat.le_induction with
  | base => decide +kernel
  | succ i hi ih =>
    have e : 3*centralBinom i ≤ centralBinom (i+1) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < i+1 by omega)
      rw [← mul_assoc,Nat.succ_mul_centralBinom_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    have := cheap_step hi
    omega

theorem ample {m : ℕ} (hn : 16≤n) : 2*(cheap n:ℚ) ≤ reserveK n m := by
  have h := central_interval ((n+1)/2) n (by omega)
  rw [middle_identity,show 2^n=2*2^(n-1) by conv_lhs => rw [show n=n-1+1 by omega,pow_succ']] at h
  let z := n.choose (n/2) * 2^(n-1)
  have hq : 2*z^2 ≤ centralBinom n ^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<n by omega)
    have he := Nat.mul_le_mul_right (z^2) (show 2*n ≤ 4*((n+1)/2) by omega)
    calc
      _ = 2*n*z^2 := by ring
      _ ≤ 4*((n+1)/2)*z^2 := he
      _ = (n+1)/2 * (2*2^(n-1)*n.choose (n/2))^2 := by unfold z;ring
      _ ≤ _ := h
  have hh : 140*z ≤ 99*centralBinom n := by
    by_contra! he
    have := Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)
    rw [mul_pow,mul_pow] at this
    norm_num at this
    omega
  have he := Nat.succ_mul_centralBinom_succ (n-1)
  rw [Nat.sub_add_cancel (by omega)] at he
  have hh' : 50*centralBinom (n-1) ≤ 13*centralBinom n := by
    have hx : 50*n ≤ 13*(2*(2*(n-1)+1)) := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0<n by omega)
    rw [← mul_assoc,mul_comm n 50]
    exact (Nat.mul_le_mul_right _ hx).trans (by rw [mul_assoc,← he];exact le_of_eq (by ring))
  have hz : n.choose m * 2^(n-1) ≤ z := Nat.mul_le_mul_right _ (Nat.choose_le_middle _ _)
  have hv := cheap_total hn
  have ha : 2*(cheap n:ℚ)+(centralBinom (n-1):ℚ)+C n m*2^(n-1) ≤ centralBinom n := by
    unfold C
    exact_mod_cast (show 2*cheap n+centralBinom (n-1)+n.choose m*2^(n-1)≤centralBinom n by omega)
  unfold reserveK
  linarith

def ratio (i : ℕ) := (2:ℚ)^i / i.factorial

theorem ratio_nn (i : ℕ) : 0 ≤ ratio i := by unfold ratio;positivity
theorem ratio_step (i : ℕ) (hi : 5 ≤ i) : 3*ratio (i+1) ≤ ratio i := by
  unfold ratio
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  have : (5:ℚ) ≤ i := by exact_mod_cast hi
  linarith

theorem ratio_small (i : ℕ) (hi : 7 ≤ i) : ratio i ≤ 1/10 := by
  induction i,hi using Nat.le_induction with
  | base => norm_num [ratio,Nat.factorial]
  | succ i hi ih => linarith only [ratio_step i (by omega),ratio_nn i,ih]

end Sparse

end PermAllN.Wave93B
