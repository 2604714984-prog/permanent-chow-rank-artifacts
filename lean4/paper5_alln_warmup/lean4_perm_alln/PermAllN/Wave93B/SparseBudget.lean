module
public import PermAllN.Wave93B.LargeReserve
public import PermAllN.Wave93B.SmallBudget

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Sparse
open Clifford
set_option maxHeartbeats 1600000


variable {v c u r : ℕ → ℚ} {k m l : ℕ}

theorem prefix_cap (h : Accounts n v c u r) (hm : 2*m<n) (hk : 5≤k) (he : k≤m) :
    seq c k + (ratio k / 2)*v m ≤ (cheap n : ℚ) + 2/5*v m := by
  have bound (j : ℕ) (hj : j≤m) : c j ≤ ratio j * v m := by
    have hu := sorted (w:=v) (m:=m) (fun i hi => h.rise i (by omega)) hj le_rfl
    rw [ratio,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (c j)]
    exact (h.cap j (by omega)).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  induction k,hk using Nat.le_induction with
  | base =>
    have hi : seq c 4 ≤ (cheap n : ℚ) := by
      rw [cheap,Nat.cast_sum]
      apply sum_le_sum
      intro i _
      rw [Nat.cast_pow]
      change c i ≤ C n i ^2
      linarith only [h.unn i,h.mass i]
    rw [seq_add]
    have := bound 5 he
    norm_num [ratio,Nat.factorial] at this ⊢
    linarith
  | succ i hi ih =>
    rw [seq_add]
    linarith only [ih (by omega),bound (i+1) he,
      mul_le_mul_of_nonneg_right (ratio_step i hi) (h.vnn m)]

theorem next_cap (h : Accounts n v c u r) (hm : 7≤m) (hn : m+(m+2)=n) :
    c (m+1) ≤ 1/5*v m := by
  have hi : c m ≤ 1/10*v m := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (ratio_small m hm) (h.vnn m))
    rw [ratio,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (c m)]
    exact h.cap _ (by omega)
  have ha : 0 < (m:ℚ)+1 := by positivity
  have he : ((m:ℚ)+1)^2 * (u (m+1) + c (m+1)) =
      ((n:ℚ)-m)^2*(u m + c m) := by
    rw [h.mass,h.mass,stepC (by omega)]
    field_simp
  have hd := h.hi (m+1) (by omega)
  push_cast at hd
  have hn' : (n:ℚ)=m+(m+2:ℚ) := by exact_mod_cast hn.symm
  have hl : ((n:ℚ)-m)^2 ≤ 2*((m:ℚ)+1)^2 := by
    have hu : (7:ℚ) ≤ m := by exact_mod_cast hm
    rw [hn']
    nlinarith
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  linarith only [h.lo m (by omega),hd,he,mul_le_mul_of_nonneg_right hl (h.cnn m),
    mul_le_mul_of_nonneg_left hi (sq_nonneg ((m:ℚ)+1))]

theorem cost_arm (h : Accounts n v c u r) (hn : 16≤n) (hk : k≤n) :
    v k + seq (A n) k ≤ earn v u r k + seq c k := by
  unfold earn
  rw [add_assoc]
  apply add_le_add_right
  rw [seq,seq,seq,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have he : i≤n := by simp only [mem_range] at hi;omega
  have hr : r i ≤ Jd n i := by
    have hn' : 0<n := by omega
    rw [Jd,div_pow,le_div_iff₀ (by positivity),mul_pow]
    linarith only [h.hi i he,mul_le_mul_of_nonneg_left
      (show u i ≤ C n i^2 by linarith only [h.mass i,h.cnn i]) (sq_nonneg (i:ℚ))]
  unfold A
  linarith only [h.mass i,hr]

theorem large_budget (h : Accounts n v c u r) (hn : 16≤n) (he : m+l=n)
    (ha : l=m+1 ∨ l=m+2) : targetCost n m + bonus n ≤ earn v u r m + earn v u r l := by
  have hm : 7≤m := by omega
  have e := prefix_cap h (m:=m) (by omega) (k:=m) (by omega) le_rfl
  have e' := mul_nonneg (div_nonneg (ratio_nn m) (by norm_num : (0:ℚ) ≤ 2)) (h.vnn m)
  have he' : seq c m + seq c l ≤ v m + v l + reserveK n m := by
    have hh := ample (m:=m) hn
    rcases ha with rfl|rfl
    · rw [seq_add]
      linarith only [e,e',hh,h.simple (m+1),h.vnn m]
    rw [seq_add,seq_add]
    linarith only [e,e',hh,h.simple (m+2),next_cap h hm he]
  have hb := base (by omega) (by omega) he
  rw [par_nat,par_nat,← Nat.cast_add,arm_pair (by omega) he,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at hb
  change seq (A n) m + seq (A n) l - targetCost n m = _ at hb
  rw [bonus,ite_eq_right (by omega),ite_eq_right (by omega)]
  linarith only [he',hb,cost_arm h hn (k:=m) (by omega),cost_arm h hn (k:=l) (by omega)]

theorem sparse_budget (h : Accounts n v c u r) (hn : 10≤n) (he : m+l=n)
    (ha : l=m+1 ∨ l=m+2) : targetCost n m + bonus n ≤ earn v u r m + earn v u r l := by
  by_cases hg : 16≤n
  · exact large_budget h hg he ha
  interval_cases n
  · rw [show m=4 by omega,show l=6 by omega];exact small10 h
  · rw [show m=5 by omega,show l=6 by omega];exact small11 h
  · rw [show m=5 by omega,show l=7 by omega];exact small12 h
  · rw [show m=6 by omega,show l=7 by omega];exact small13 h
  · rw [show m=6 by omega,show l=8 by omega];exact small14 h
  · rw [show m=7 by omega,show l=8 by omega];exact small15 h
end Sparse

end PermAllN.Wave93B
