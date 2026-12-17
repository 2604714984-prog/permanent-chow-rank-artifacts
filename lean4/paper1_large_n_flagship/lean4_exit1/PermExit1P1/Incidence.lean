module

public import PermExit1P1.Separation
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset Matrix Module
noncomputable section
namespace Perm86.P1

variable {N k s : ℕ}

theorem sliceCard (N s : ℕ) : Fintype.card (Slice N s) = N.choose s := by
  simp [Slice, Fintype.card_finset_len]

theorem intervalCount (A B : Finset (Fin N)) (hab : A ⊆ B) (hak : A.card ≤ k) :
    (∑ S : Slice N k, if A ⊆ S.val ∧ S.val ⊆ B then (1:ℝ) else 0) =
      ((B.card - A.card).choose (k-A.card) : ℝ) := by
  rw [sum_boole, ← card_sdiff_of_subset hab, ← card_powersetCard]
  congr 1
  have hdis (R) (hR : R ∈ powersetCard (k-A.card) (B \ A)) : Disjoint A R :=
    disjoint_left.mpr fun _ ha hr => (mem_sdiff.mp ((mem_powersetCard.mp hR).1 hr)).2 ha
  refine card_bij' (fun S _ => S.val \ A)
    (fun R hR => ⟨A ∪ R, by rw [card_union_of_disjoint (hdis R hR),
      (mem_powersetCard.mp hR).2]; omega⟩) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h1,h2⟩ := (mem_filter.mp hS).2
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff h2 Subset.rfl,
      by rw [card_sdiff_of_subset h1, S.property]⟩
  · intro R hR
    exact mem_filter.mpr ⟨mem_univ _, subset_union_left,
      union_subset hab ((mem_powersetCard.mp hR).1.trans sdiff_subset)⟩
  · intro S hS
    exact Subtype.ext (union_sdiff_of_subset (mem_filter.mp hS).2.1)
  · intro R hR
    exact union_sdiff_cancel_left (hdis R hR)

theorem underCount (A : Finset (Fin N)) (k : ℕ) :
    (∑ S : Slice N k, if S.val ⊆ A then (1:ℝ) else 0) = A.card.choose k := by
  simpa using intervalCount (k := k) ∅ A (empty_subset _) (by simp)

theorem overCount (A : Finset (Fin N)) (k : ℕ) (hk : k ≤ N) :
    (∑ S : Slice N k, if A ⊆ S.val then (1:ℝ) else 0) = (N-A.card).choose (N-k) := by
  by_cases ha : A.card ≤ k
  · have e := intervalCount (k := k) A univ (subset_univ _) ha
    rw [Nat.choose_symm (show N-k ≤ N-A.card by omega) |>.symm,
      show N-A.card-(N-k) = k-A.card by omega]
    simpa using e
  · have hc := card_le_univ A
    rw [Fintype.card_fin] at hc
    rw [Nat.choose_eq_zero_of_lt (show N-A.card < N-k by omega), Nat.cast_zero]
    refine sum_eq_zero fun S _ => ite_eq_right fun h => ha ?_
    exact S.property ▸ card_le_card h

def inc (N a b : ℕ) : Matrix (Slice N b) (Slice N a) ℝ :=
  .of fun B A => if A.val ⊆ B.val then 1 else 0

theorem incSelf (N a : ℕ) : inc N a a = 1 := by
  ext A B
  have e : B.val ⊆ A.val ↔ A = B :=
    ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h (by rw [A.property,B.property])).symm,
      by rintro rfl; exact Subset.rfl⟩
  simp only [inc, of_apply, e, Matrix.one_apply]

theorem incChain {a b c : ℕ} (hab : a ≤ b) :
    inc N b c * inc N a b = ((c-a).choose (b-a) : ℝ) • inc N a c := by
  ext C A
  simp only [Matrix.mul_apply, inc, of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : A.val ⊆ C.val
  · rw [ite_eq_left h, mul_one]
    have e := intervalCount (k := b) A.val C.val h (by rw [A.property]; exact hab)
    rw [A.property,C.property] at e
    refine Eq.trans (sum_congr rfl fun B _ => ?_) e
    split_ifs <;> grind
  · rw [ite_eq_right h, mul_zero]
    refine sum_eq_zero fun B _ => ?_
    split_ifs with h1 h2
    · exact (h (h2.trans h1)).elim
    all_goals simp

theorem commonUpper {a b t : ℕ} (ht : t ≤ N) (B : Slice N b) (A : Slice N a) :
    ((inc N b t)ᵀ * inc N a t) B A =
      ((N-(B.val ∪ A.val).card).choose (N-t) : ℝ) := by
  rw [← overCount _ _ ht, Matrix.mul_apply]
  refine sum_congr rfl fun R _ => ?_
  simp only [transpose_apply, inc, of_apply, union_subset_iff]
  split_ifs <;> grind

theorem commonLower {a b : ℕ} (t : ℕ) (B : Slice N b) (A : Slice N a) :
    (inc N t b * (inc N t a)ᵀ) B A = ((B.val ∩ A.val).card.choose t : ℝ) := by
  rw [← underCount, Matrix.mul_apply]
  refine sum_congr rfl fun R _ => ?_
  simp only [transpose_apply, inc, of_apply, subset_inter_iff]
  split_ifs <;> grind

theorem lowerInc (h : s+1 ≤ N) :
    (inc N s (s+1))ᵀ * inc N (k+1) (s+1) =
      ((N:ℝ)-s-(k+1)) • inc N (k+1) s + inc N k s * (inc N k (k+1))ᵀ := by
  ext S A
  rw [commonUpper h, Matrix.add_apply, commonLower, Matrix.smul_apply, smul_eq_mul]
  have e := card_union_add_card_inter S.val A.val
  rw [S.property, A.property] at e
  simp only [inc, of_apply]
  by_cases ha : A.val ⊆ S.val
  · rw [ite_eq_left ha, union_eq_left.mpr ha, inter_eq_right.mpr ha, S.property, A.property,
      show N-(s+1) = N-s-1 by omega, Nat.choose_symm (show 1 ≤ N-s by omega),
      Nat.choose_one_right, Nat.choose_succ_self_right, Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [ite_eq_right ha, mul_zero, zero_add]
    have hi : (S.val ∩ A.val).card < k+1 := by
      by_contra! hn
      have he := eq_of_subset_of_card_le inter_subset_right
        (show A.val.card ≤ (S.val ∩ A.val).card by rw [A.property]; exact hn)
      exact ha (inter_eq_right.mp he)
    by_cases he : (S.val ∩ A.val).card = k
    · rw [show (S.val ∪ A.val).card = s+1 by omega, he, Nat.choose_self, Nat.choose_self]
    · rw [Nat.choose_eq_zero_of_lt (show N-(S.val ∪ A.val).card < N-(s+1) by
        have hc := card_le_univ (S.val ∪ A.val)
        rw [Fintype.card_fin] at hc
        omega), Nat.choose_eq_zero_of_lt (by omega)]

end Perm86.P1
