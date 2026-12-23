import PermExit1.MergeBook
import PWidth

/-!
Ordinary ranks in the two parity lists of Paper 1. This file concerns
the estimates before the case of equality. No condition is imposed on
the products outside the batch being estimated.
-/

noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1800
namespace Paper1.ScalarBand
open Finset PermExit1 PermExit1.F4_0 PermExit1P3
open Perm86.Merge Perm86.Merge.W PermExit1P3.Book PermExit1P3.Transport
open scoped Classical
universe u v
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v} [Fintype ι]
    (L : ι → Parent K n) (h : 2 ≤ n) (M : Finset ι)

/-- The actual ordinary joint rank is bounded by the sum of the quotient
dimensions of its coordinates. -/
theorem rank_le (X : Finset ι) (j : ℕ) (hj : j ≤ n) (b : ℕ)
    (hb : ∀ i ∈ X, Htrue (L i) j hj ≤ b) :
    zRank L h X j hj ≤ X.card * b := by
  let a := PermExit1P3C.ordinary K n ι L h
  have z : zRank L h X j hj = PermExit1P3C.zRank a X j hj := z_eq a X j hj
  rw [z]
  apply ((slots L h).zRank_le_sum_Htrue a X j hj).trans
  exact (sum_le_sum (s := X) (g := fun _ => b) (fun i hi => hb i hi)).trans_eq
    (by rw [sum_const,smul_eq_mul])

theorem widthRank (X : Finset ι) (j : ℕ) (hj : j ≤ n) (b : ℕ)
    (hw : ∀ i ∈ X, width (L i) (by omega) ≤ b) :
    zRank L h X j hj ≤ X.card * (b+j-1).choose j := by
  apply rank_le L h X j hj
  intro i hi
  obtain ⟨a,c⟩ := widthBoundH (L i) h j hj
  exact a.trans (c.trans (Nat.choose_le_choose j (by have := hw i hi; omega)))

theorem slotRank (X : Finset ι) (j : ℕ) (hj : j ≤ n) :
    zRank L h X j hj ≤ X.card * center n := by
  apply rank_le L h X j hj
  intro i hi
  have a := (widthBoundH (L i) h j hj).1.trans (Submodule.finrank_le _)
  rw [layer_finrank] at a
  exact a.trans (Nat.choose_le_middle j n)

private theorem nextWidth (h : 2 ≤ n) :
    (midWidth n+(cut n+1)-1).choose (cut n+1) ≤
      4 * (midWidth n+cut n-1).choose (cut n) := by
  let t := cut n
  let b := midWidth n
  have lo : 1 ≤ b+t := (show 1 ≤ b by unfold b midWidth; omega).trans (Nat.le_add_right _ _)
  have hi : b+t ≤ 4 * (t+1) := by unfold b t midWidth cut; omega
  have e : (b+t-1).choose t * (b+t) = (b+t).choose (t+1) * (t+1) :=
    PermExit1P3C.nat_choose_step_both (b+t) (t+1) lo (by omega)
  change (b+(t+1)-1).choose (t+1) ≤ 4 * (b+t-1).choose t
  apply le_of_mul_le_mul_right _ (Nat.succ_pos t)
  rw [show b+(t+1)-1=b+t by omega, ← e]
  exact (Nat.mul_le_mul_left _ hi).trans_eq (by rw [Nat.succ_eq_add_one]; ring)

private theorem layerStep (h : 2 ≤ n) : n.choose (cut n) ≤ n.choose (cut n+1) := by
  apply le_of_mul_le_mul_right _ (Nat.succ_pos (cut n))
  rw [Nat.choose_succ_right_eq]
  exact Nat.mul_le_mul_left _ (by unfold cut; omega)

/-- All three inputs to the two-endpoint estimate. The lower width
cutoff for the middle class is unnecessary here. -/
theorem narrowWidth (X : Finset ι)
    (hw : ∀ i ∈ X, width (L i) (by omega) ≤ midWidth n) :
    WidthInput X (ledger L h M) := by
  have hc : cut n ≤ n := by unfold cut; omega
  have hp : primary n ≤ n := by simp [primary,endW]; omega
  constructor
  · rw [cost L h _ hc, midCount]
    have b := (Nat.le_add_left _ _).trans_eq (balanceRanks L h X _ hc).1
    exact_mod_cast b.trans (widthRank L h X _ hc _ hw)
  · intro a
    let j := align (cut n) (endW n a)
    have adj : j = cut n ∨ j = cut n+1 := by unfold j align; omega
    have hj : j ≤ n := by unfold cut at *; omega
    have den : layer n (cut n) ≤ layer n j := by
      rcases adj with e|e
      · rw [e]
      · rw [e, layer, layer]; exact_mod_cast layerStep h
    have num : (midWidth n+j-1).choose j ≤ 4*(midWidth n+cut n-1).choose (cut n) := by
      rcases adj with e|e
      · rw [e]; omega
      · rw [e]; exact nextWidth h
    have k := (Nat.le_add_right _ _).trans_eq (balanceRanks L h X j hj).1
    have b : kRank L h X j hj ≤ 4 * X.card * (midWidth n+cut n-1).choose (cut n) :=
      ((k.trans (widthRank L h X j hj _ hw)).trans (Nat.mul_le_mul_left _ num)).trans_eq (by ring)
    change (ledger L h M).k X j / layer n j ≤ _
    rw [priced L h _ hj, midCount]
    exact div_le_div₀ (by positivity) (by exact_mod_cast b) (layerPos hc) den
  · rw [zVal L h _ hp, d]
    exact_mod_cast slotRank L h X _ hp

theorem widthInput : WidthInput ((reads L h).middle M) (ledger L h M) :=
  narrowWidth L h M _ (fun _ hi => (mem_filter.mp hi).2.2)

/-- Both inequalities of (29), including the two labeled endpoints.
The explicit numerical range guarantees all entropy estimates. -/
theorem equation29 (hn : Tall n) :
    let w := ledger L h M
    let X := (reads L h).middle M
    let a := X.card * (((PermExit1P3.G n:ℝ)+center n)*midCount n/(layer n (cut n))^2 +
        8*midCount n/layer n (cut n)+beta n (align (cut n)))
    cutCost X w + ∑ arm : Bool, w.c X (endW n arm)/d n ≤ a ∧ a ≤ decay n * X.card := by
  intro w X a
  refine ⟨width_both hn.window (filter_subset ..) (widthInput L h M),?_⟩
  rw [mul_comm (decay n)]
  exact mul_le_mul_of_nonneg_left hn.entropy.middle (by positivity)

end Paper1.ScalarBand
