module
public import PermAllN.Ratio
public import PermAllN.Wave93.Arms

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Clifford
set_option maxHeartbeats 1600000

open Nat (centralBinom)

def C (n i : ℕ) : ℚ := n.choose i
def Jd (n i : ℕ) : ℚ := (C n i * i / n)^2
def A (n i : ℕ) : ℚ := (C n i)^2 - Jd n i
def reserveK (n m : ℕ) : ℚ :=
  (centralBinom n : ℚ) - (centralBinom (n-1) : ℚ) - C n m * 2^(n-1)

def seq (f : ℕ → ℚ) (m : ℕ) := ∑ j ∈ Finset.range (m+1), f j
def parity (f : ℕ → ℚ) (m : ℕ) : ℚ :=
  Nat.twoStepInduction (motive:=fun _ => ℚ) (f 0) (f 1) (fun j a _ => a+f (j+2)) m

theorem seq_add (f : ℕ → ℚ) (m : ℕ) : seq f (m+1) = seq f m + f (m+1) :=
  sum_range_succ ..
theorem parity_add (f : ℕ → ℚ) (m : ℕ) : parity f (m+2) = parity f m + f (m+2) := rfl
theorem parity_step (f : ℕ → ℚ) (m : ℕ) :
    parity f m + parity f (m+1) = seq f (m+1) := by
  induction m with
  | zero => rw [seq_add];simp [seq];rfl
  | succ m ih => rw [parity_add,seq_add _ (m+1),← ih];ring

theorem reserve_pos {m : ℕ} (hn : 3 ≤ n) : 2 ≤ reserveK n m := by
  suffices centralBinom (n-1) + n.choose (n/2) * 2^(n-1) + 2 ≤ centralBinom n by
    have he := Nat.mul_le_mul_right (2^(n-1)) (Nat.choose_le_middle m n)
    unfold reserveK C
    have ha : centralBinom (n-1) + n.choose m * 2^(n-1) + 2 ≤ centralBinom n := by omega
    have hb : (centralBinom (n-1) : ℚ) + n.choose m * (2:ℚ)^(n-1) + 2 ≤ centralBinom n := by
      exact_mod_cast ha
    linarith
  by_cases hs : n < 6
  · interval_cases n <;> decide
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
  have hc : 924 ≤ centralBinom n := Nat.centralBinom_strictMono.monotone (by omega : 6 ≤ n)
  have he := Nat.succ_mul_centralBinom_succ (n-1)
  rw [Nat.sub_add_cancel (by omega)] at he
  have hh' : 11*centralBinom (n-1) ≤ 3*centralBinom n := by
    have hx : 11*n ≤ 3*(2*(2*(n-1)+1)) := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0<n by omega)
    rw [← mul_assoc,mul_comm n 11]
    exact (Nat.mul_le_mul_right _ hx).trans (by rw [mul_assoc,← he];exact le_of_eq (by ring))
  change centralBinom (n-1) + z + 2 ≤ _
  omega

theorem reflect_sq {m l : ℕ} (h : m+l=n) :
    seq (fun i => C n i ^2) m + seq (fun i => C n i ^2) l =
      (centralBinom n : ℚ) + C n m ^2 := by
  let f := fun i => C n i ^2
  have hs : ∑ i ∈ Finset.range (n+1), f i = (centralBinom n : ℚ) := by
    unfold f C
    rw [Nat.centralBinom_eq_two_mul_choose,← Nat.sum_range_choose_sq]
    push_cast
    rfl
  have he : (∑ i ∈ Finset.range m, f i) + seq f l = (centralBinom n : ℚ) := by
    rw [← hs,show n+1=m+(l+1) by omega,sum_range_add]
    apply congrArg (_ + ·)
    unfold seq
    rw [← sum_range_reflect f]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    unfold f C
    rw [show l+1-1-j=n-(m+j) by omega,Nat.choose_symm (by omega)]
  change seq f m + seq f l = _ + f m
  rw [← he]
  unfold seq
  rw [sum_range_succ _ m]
  ring

theorem Jd_succ (n i : ℕ) : Jd (n+1) (i+1) = C n i ^2 := by
  have h : (C (n+1) (i+1) * ((i+1:ℕ):ℚ)) = ((n+1:ℕ):ℚ)*C n i := by
    unfold C
    exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
  rw [Jd,h,mul_div_cancel_left₀ _ (by positivity)]

theorem seq_Jd (n m : ℕ) : seq (Jd (n+1)) (m+1) = seq (fun i => C n i ^2) m := by
  unfold seq
  rw [sum_range_succ']
  simp [Jd_succ,show Jd (n+1) 0=0 by simp [Jd]]

theorem par_nat (n m : ℕ) : parity (C n) m = (arm n.choose m : ℚ) := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more i ih _ => rw [parity_add,arm_add,Nat.cast_add,ih];rfl

theorem base {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) (h : m+l=n) :
    seq (A n) m + seq (A n) l - C n m * (parity (C n) m + parity (C n) l) = reserveK n m := by
  have es : seq (Jd n) m + seq (Jd n) l = (centralBinom (n-1) : ℚ) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [seq_Jd,seq_Jd,show (k+1)-1=k by omega]
    have e := reflect_sq (n:=k) (m:=m) (l:=l+1) (by omega)
    rw [seq_add _ l,show C k (l+1) = C k m by
      unfold C;rw [show l+1=k-m by omega,Nat.choose_symm (by omega)]] at e
    linarith
  have eq (k : ℕ) : seq (A n) k = seq (fun i => C n i ^2) k - seq (Jd n) k := by
    simp [seq,A,sum_sub_distrib]
  rw [eq,eq,par_nat,par_nat,← Nat.cast_add,arm_pair (by omega) h]
  have := reflect_sq h
  unfold reserveK
  push_cast
  change _ - C n m * (2^(n-1)+C n m) = _
  linarith

end Clifford

end PermAllN.Wave93B
