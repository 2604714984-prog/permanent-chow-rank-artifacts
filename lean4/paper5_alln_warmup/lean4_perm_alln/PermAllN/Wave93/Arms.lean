module
public import PermAllN.Wave93.Ledger

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

theorem pascal_arm (a k : ℕ) :
    arm (a+1).choose k = ∑ i ∈ Finset.range (k+1), a.choose i := by
  induction k using Nat.twoStepInduction with
  | zero => simp [arm_zero]
  | one =>
    rw [arm_one,sum_range_succ,sum_range_one,Nat.choose_succ_succ']
  | more k h _ =>
    rw [arm_add,h,Nat.choose_succ_succ',sum_range_succ _ (k+2),sum_range_succ _ (k+1),← add_assoc]

theorem reflected (a k : ℕ) (hk : k ≤ a+1) :
    (∑ i ∈ Finset.range k, a.choose i) +
      (∑ i ∈ Finset.range (a+1-k), a.choose i) = 2^a := by
  have h := Nat.sum_range_choose a
  conv_lhs =>
    lhs
    rw [← sum_range_reflect]
  rw [add_comm]
  have hn : a+1-k+k = a+1 := by omega
  conv_rhs => rw [← h]; arg 1; rw [← hn]
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [← Nat.choose_symm (show a+1-k+i ≤ a by omega),show a-(a+1-k+i) = k-1-i by omega]

theorem arm_pair {k l : ℕ} (hn : 1 ≤ n) (h : k+l=n) :
    arm n.choose k + arm n.choose l = 2^(n-1) + n.choose k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [pascal_arm,pascal_arm,Nat.succ_sub_one]
  cases k with
  | zero =>
    obtain rfl : l = a+1 := by omega
    rw [sum_range_succ _ (a+1),Nat.sum_range_choose,Nat.choose_eq_zero_of_lt (by omega)]
    simp [add_comm]
  | succ k =>
    have e := reflected a k (by omega)
    rw [show a+1-k = l+1 by omega] at e
    rw [sum_range_succ _ (k+1),sum_range_succ _ k,Nat.choose_succ_succ',← e]
    omega

abbrev Grows (L : I → Parent K n) (j : ℕ) :=
  width L j * n.choose (j+2) ≤ finrank K (M L (j+2)) * n.choose j

variable [Fintype I] [CharZero K] {w : I → K} {L : I → Parent K n}

theorem arm_growth (h : TrueTable w L) (e : ℕ) (hn : e ≤ n)
    (hg : ∀ j, j+2 ≤ e → Grows L j) :
    arm n.choose e * n.choose e ≤ width L e := by
  induction e using Nat.twoStepInduction with
  | zero => rw [arm_zero,← pow_two]; exact width_lower h _
  | one => rw [arm_one,← pow_two]; exact width_lower h _
  | more j ih _ =>
    have hj := ih (by omega) (fun k hk => hg k (by omega))
    have he := (Nat.mul_le_mul_right _ hj).trans (hg j le_rfl)
    rw [mul_right_comm] at he
    have hm := Nat.le_of_mul_le_mul_right he (Nat.choose_pos (by omega : j ≤ n))
    rw [arm_add,add_mul,← pow_two,← true_width h]
    exact Nat.add_le_add_right hm _

theorem from_growth (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hn : 2 ≤ n)
    (hg : ∀ j, 2*j+2 ≤ n → Grows L j) :
    2^(n-1) ≤ Fintype.card I := by
  let k := (n-1)/2
  let l := n-k
  have hk : k+l=n := by unfold k l; omega
  have ha : 2*k ≤ n+2 := by unfold k; omega
  have hb : 2*l ≤ n+2 := by unfold l k; omega
  have H := (Nat.add_le_add (arm_growth h k (by omega) (fun j hj => hg j (by omega)))
    (arm_growth h l (by omega) (fun j hj => hg j (by omega)))).trans (complementary h hw hk)
  rw [show n.choose l = n.choose k from Nat.choose_symm (by omega),← add_mul,
    arm_pair (by omega : 1 ≤ n) hk,add_mul,pow_two] at H
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right H) (Nat.choose_pos (by omega))

end PermAllN.Wave93
