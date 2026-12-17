module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Tactic.Linarith

open Finset
namespace PermPaper4Barriers.Band
@[expose] public section

/-- Character count for a free endpoint of order k. -/
def loss (n k : ℕ) := ∑ i ∈ range n, if i + 2 ≤ k then (n-1).choose i else 0

/-- The window is clipped at both ends, including when k = 0. -/
def window (n a k : ℕ) :=
  ∑ i ∈ range n, if k ≤ i + 1 ∧ i ≤ k + a then (n-1).choose i else 0

def U (n a : ℕ) := (range (n-a+1)).sup (window n a)

variable {n a k l : ℕ}

theorem split_window (hn : 1 ≤ n) (hk : k + a ≤ n) :
    window n a k + loss n k + loss n (n-k-a) = 2^(n-1) := by
  unfold window loss
  rw [← sum_range_reflect (fun i => if i+2 ≤ n-k-a then (n-1).choose i else 0) n,
    ← sum_add_distrib, ← sum_add_distrib, ← Nat.sum_range_choose,
    Nat.sub_add_cancel hn]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have h := Nat.choose_symm (show i ≤ n-1 by omega)
  simp only [h]
  split_ifs <;> omega

theorem loss_mono (n : ℕ) (h : k ≤ l) : loss n k ≤ loss n l := by
  apply sum_le_sum
  intro i _
  split_ifs <;> omega

theorem loss_pos (hn : 1 ≤ n) (h : 2 ≤ k) : 1 ≤ loss n k := by
  unfold loss
  apply le_trans _ (single_le_sum (f := fun i => if i+2 ≤ k then (n-1).choose i else 0)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (show 0 < n by omega)))
  simp [h]

theorem matched (hn : 1 ≤ n) (ha : a ≤ n) (h : n ≤ k + l + a) :
    2^(n-1) ≤ U n a + loss n k + loss n l := by
  let j := min k (n-a)
  rw [← split_window (a := a) (k := j) hn (by unfold j; omega)]
  exact Nat.add_le_add (Nat.add_le_add
    (le_sup (f := window n a) (mem_range.mpr (by unfold j; omega)))
    (loss_mono n (min_le_left ..))) (loss_mono n (by unfold j; omega))

theorem strict (ha : a + 3 ≤ n) : U n a ≤ 2^(n-1)-1 := by
  apply Finset.sup_le
  intro j hj
  rw [mem_range] at hj
  have h := split_window (n := n) (a := a) (k := j) (by omega) (by omega)
  rcases le_or_gt 2 j with e|e
  · have := loss_pos (n := n) (by omega) e
    omega
  · have := loss_pos (n := n) (k := n-j-a) (by omega) (by omega)
    omega

theorem peak (n a : ℕ) : U n a ≤ (a+2) * (n-1).choose ((n-1)/2) := by
  apply Finset.sup_le
  intro j _
  unfold window
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ _ (fun i _ => Nat.choose_le_middle i (n-1))).trans ?_
  rw [nsmul_eq_mul, Nat.cast_id]
  apply Nat.mul_le_mul_right
  have h : (range n).filter (fun i => j ≤ i+1 ∧ i ≤ j+a) ⊆ Icc (j-1) (j+a) := by
    intro i hi
    simp only [mem_filter, mem_range, mem_Icc] at *
    omega
  exact (card_le_card h).trans (by rw [Nat.card_Icc]; omega)

set_option maxHeartbeats 2000000 in
theorem eleven : U 11 1 = 672 ∧ U 11 2 = 792 ∧ U 11 3 = 912 := by decide +kernel

theorem single (hn : 1 ≤ n) (h : k + k + a = n) :
    window n a k + 2 * loss n k = 2^(n-1) := by
  have e := split_window (n := n) (a := a) (k := k) hn (by omega)
  rw [show n-k-a = k by omega] at e
  omega

/-- For positive n, sqrt(n-1)+1 is the ceiling of sqrt(n). -/
theorem sqrt_cut (hn : 12 ≤ n) : 2 ≤ n/2 - (Nat.sqrt (n-1) + 1) := by
  have h := Nat.sqrt_le (n-1)
  by_cases he : Nat.sqrt (n-1) ≤ 3
  · omega
  have : 2 * Nat.sqrt (n-1) + 5 ≤ n-1 := by
    nlinarith [Nat.sub_add_cancel (show 1 ≤ n by omega)]
  omega

end
end PermPaper4Barriers.Band
