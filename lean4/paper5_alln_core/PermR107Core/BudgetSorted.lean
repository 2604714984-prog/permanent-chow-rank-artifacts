module
public import PermR107Core.BudgetGreedy
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace PermR107Core
open Finset

variable {n k : ℕ}

def initSlots (σ : Equiv.Perm (Fin n)) (a : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => (σ.symm i).val < a)

def ordered (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < n then x (σ ⟨j,h⟩) else 0

theorem initSlots_full (σ : Equiv.Perm (Fin n)) : initSlots σ n = univ := by
  ext i
  simp [initSlots]

theorem initSlots_sum (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) {a : ℕ} (ha : a ≤ n) :
    ∑ j ∈ range a, ordered σ x j = ∑ i ∈ initSlots σ a, x i := by
  induction a with
  | zero => simp [initSlots]
  | succ a ih =>
    have ha' : a < n := by omega
    have he : initSlots σ (a+1) = insert (σ ⟨a,ha'⟩) (initSlots σ a) := by
      ext i
      simp only [initSlots, mem_filter, mem_univ, true_and, mem_insert]
      rw [Nat.lt_succ_iff, le_iff_eq_or_lt, ← Fin.ext_iff (b := ⟨a,ha'⟩), Equiv.symm_apply_eq]
    rw [sum_range_succ, ih (by omega), he, sum_insert (by simp [initSlots]), ordered,
      dite_eq_left ha', add_comm]

theorem initSlots_card (σ : Equiv.Perm (Fin n)) {a : ℕ} (ha : a ≤ n) :
    (initSlots σ a).card = a := by
  have h := initSlots_sum σ (fun _ => 1) ha
  have h' : (∑ j ∈ range a, ordered σ (fun _ => 1) j) = ∑ _ ∈ range a, (1:ℝ) := by
    refine sum_congr rfl fun j hj => ?_
    simp [ordered, (mem_range.mp hj).trans_le ha]
  rw [h'] at h
  simpa using h.symm

theorem ordered_sum (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (f : ℝ → ℝ) :
    ∑ j ∈ range n, f (ordered σ x j) = ∑ i, f (x i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => f (ordered σ x j))]
  simpa [ordered, Function.comp_def] using Equiv.sum_comp σ (fun i => f (x i))

def SortedPrefix (u : ℕ → ℝ) (n : ℕ) := ∀ i j, i ≤ j → j < n → u i ≤ u j

/-- Every strict prefix of a minimum-norm marginal saturates its truncated
rank, via one greedy vertex and the nonnegative Abel summands. -/
theorem strict_prefix_saturated {M : Matroid (Fin n)} (hk : k ≤ slotRank M univ)
    {x : Fin n → ℝ} (hx : x ∈ marginals M k) (hm : IsMinOn sqNorm (marginals M k) x)
    (σ : Equiv.Perm (Fin n)) (hs : SortedPrefix (ordered σ x) n) :
    ∀ i, i+1 < n → ordered σ x i < ordered σ x (i+1) →
      (∑ j ∈ range (i+1), ordered σ x j) =
        (min k (slotRank M (initSlots σ (i+1))) : ℕ) := by
  have hA : Monotone (initSlots σ) := by
    intro a b hab i hi
    simp only [initSlots, mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.trans_le hab
  obtain ⟨T,hT,_,_,ht⟩ := greedy_chain M k (initSlots σ) hA n
  have htk := ht n le_rfl
  rw [initSlots_full, univ_inter, min_eq_left hk] at htk
  have hy : vertex T ∈ marginals M k :=
    subset_convexHull ℝ (vertices M k) ⟨T,hT,htk,rfl⟩
  let u := ordered σ x
  let g := fun j => ordered σ (vertex T) j - u j
  have he : ∀ a ≤ n, (∑ j ∈ range a, g j) =
      ((min k (slotRank M (initSlots σ a)) : ℕ) : ℝ) - ∑ j ∈ range a, u j := by
    intro a ha
    unfold g
    rw [sum_sub_distrib, initSlots_sum σ (vertex T) ha, vertex_sum, ht a ha]
  have hpos : ∀ a ≤ n, 0 ≤ ∑ j ∈ range a, g j := by
    intro a ha
    rw [he a ha, sub_nonneg]
    unfold u
    rw [initSlots_sum σ x ha]
    exact (marginal_sum_rank hx _).2
  have hzero : (∑ j ∈ range n, g j) = 0 := by
    rw [he n le_rfl]
    unfold u
    rw [initSlots_sum σ x le_rfl, initSlots_full, min_eq_left hk,
      (marginal_sum_rank hx univ).1, sub_self]
  have hlin : 0 ≤ ∑ j ∈ range n, u j * g j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => u j * g j), ←
      show (∑ i, x i * (vertex T i - x i)) = ∑ i : Fin n, u i * g i from by
        simpa [u, g, ordered] using (Equiv.sum_comp σ (fun i => x i * (vertex T i - x i))).symm]
    exact marginal_variation hx hm hy
  have habel := sum_range_by_parts u g n
  simp only [smul_eq_mul, hzero, mul_zero, zero_sub] at habel
  rw [habel, le_neg_iff_add_nonpos_left, add_zero] at hlin
  have hh : ∀ j ∈ range (n-1), 0 ≤ (u (j+1)-u j) * ∑ i ∈ range (j+1), g i := by
    intro j hj
    have := mem_range.mp hj
    exact mul_nonneg (sub_nonneg.mpr (hs j (j+1) (by omega) (by omega)))
      (hpos _ (by omega))
  intro i hi his
  have hz := (sum_eq_zero_iff_of_nonneg hh).mp (le_antisymm hlin (sum_nonneg hh)) i
    (mem_range.mpr (by omega))
  have h := (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr his).ne'
  rw [he _ hi.le] at h
  exact (sub_eq_zero.mp h).symm

/-- Abel comparison at strict breaks alone is enough for the variance
estimate; constant blocks need no interpolation choice. -/
theorem strict_break_variance {u d : ℕ → ℝ} (hs : SortedPrefix u n)
    (he : ∑ j ∈ range n, u j = ∑ j ∈ range n, d j)
    (hb : ∀ i, i+1 < n → u i < u (i+1) →
      ∑ j ∈ range (i+1), d j ≤ ∑ j ∈ range (i+1), u j)
    (c : ℝ) :
    (∑ j ∈ range n, (u j-c)^2) ≤ ∑ j ∈ range n, (d j-c)^2 := by
  have hzero : (∑ i ∈ range n, (d i - u i)) = 0 := by rw [sum_sub_distrib, he, sub_self]
  have habel := sum_range_by_parts (fun i => u i - c) (fun i => d i - u i) n
  simp only [smul_eq_mul, hzero, mul_zero, zero_sub, sub_sub_sub_cancel_right] at habel
  have hpos : 0 ≤ ∑ i ∈ range n, (u i-c)*(d i-u i) := by
    rw [habel, neg_nonneg]
    refine sum_nonpos (fun i hi => ?_)
    have hi' : i+1 < n := by have := mem_range.mp hi; omega
    rcases (hs i (i+1) (by omega) hi').eq_or_lt with h|h
    · rw [h, sub_self, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le)
        (by rw [sum_sub_distrib]; exact sub_nonpos.mpr (hb i hi' h))
  have hsum : (∑ i ∈ range n, (u i-c)^2) + 2 * (∑ i ∈ range n, (u i-c)*(d i-u i))
      ≤ ∑ i ∈ range n, (d i-c)^2 := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun i _ => by nlinarith [sq_nonneg (d i-u i)])
  linarith

end PermR107Core
