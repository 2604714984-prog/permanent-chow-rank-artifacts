module

public import PermExit1P2.LexExcess

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s : ℕ}

namespace Lex
open Initial
variable {Y : Space K n s} {R P S : Flags n} {r : History n} {i : Fin n}

variable {Z : Space K n (s+1)}

theorem lifted (a : liftable i (piece Y i false) (piece Z i true)) (hi : i ∉ S) :
    mark r (piece Y i false) S ≤ mark r (piece Z i true) (insert i S) := by
  by_cases e : lead r (piece Y i false) S
  · rw [markOne e,markOne (a.leads e hi)]
  rw [markZero e]
  rcases binary r (piece Z i true) (insert i S) with h|h <;> simp [h]

theorem active (a : liftable i (piece Y i false) (piece Z i true))
    (h : Supported R P Y) (g : Supported R P Z) (e : R ∪ r.toFinset=univ) :
    misses r Y Z i ≤ extra r Y i+extra r Z i := by
  rw [misses,← extraNo h e,← extraYes g e,← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  split
  · simp
  next u =>
    have y := markOrder (r:=r) (S:=S) (leadMono (show piece Y i false ≤ Y from inf_le_left))
    have z := markOrder (r:=r) (Y:=Z) (leadImage i (mem_insert_self i S))
    exact max_le (by linarith only [lifted (r:=r) a u]) (by linarith only [y,z])

theorem first (a : liftable i (piece Y i false) (piece Z i true)) (r : History n) :
    misses (i::r) Y Z i = 0 := by
  apply sum_eq_zero
  intro S _
  split
  · rfl
  next u =>
    rw [markStep,markStep,show bit i S=false by simp [bit,u],
      show bit i (insert i S)=true by simp [bit]]
    exact max_eq_right (sub_nonpos.mpr (lifted a u))

theorem missSplit (r : History n) (Y : Space K n s) (Z : Space K n (s+1))
    (j i : Fin n) : misses (j::r) Y Z i ≤
      misses r (piece Y j true) (piece Z j true) i +
      misses r (piece Y j false) (piece Z j false) i := by
  unfold misses
  rw [← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  split
  · simp
  rw [markSplit,markSplit]
  rw [add_sub_add_comm]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem missCap (i : Fin n) (h : Supported R P Y) (e : R ∪ r.toFinset=univ)
    (Z : Space K n (s+1)) : misses r Y Z i ≤ dim Y := by
  rw [← mass r h e]
  apply sum_le_sum
  intro S _
  have y : 0 ≤ mark r Y S := by rcases binary r Y S with a|a <;> simp [a]
  split
  · exact y
  exact max_le (sub_le_self _ (by
    rcases binary r Z (insert i S) with a|a <;> simp [a])) y

theorem upWords (h : S ∈ Swap.all n s) (G : Flags n → ℝ) :
    (∑ T ∈ Swap.all n (s+1), if S ⊆ T then G T else 0) =
      ∑ i : Fin n, if i ∈ S then 0 else G (insert i S) := by
  rw [← sum_filter]
  conv_rhs => arg 2;ext i;rw [← ite_not]
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => insert i S) ?_ ?_ ?_ (by intros;rfl)
  · intro i hi
    have v := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨Swap.memAll.mpr (by rw [card_insert_of_notMem v,Swap.memAll.mp h]),
      subset_insert _ _⟩
  · intro i hi j _ f
    exact (mem_insert.mp (f ▸ mem_insert_self i S : i ∈ insert j S)).resolve_right (mem_filter.mp hi).2
  intro T ht
  obtain ⟨a,d⟩ := mem_filter.mp ht
  have t : (T \ S).card=1 := by rw [card_sdiff_of_subset d,Swap.memAll.mp h,Swap.memAll.mp a];omega
  obtain ⟨i,u⟩ := card_eq_one.mp t
  have q : i ∈ T \ S := by simp [u]
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp q).2⟩,?_⟩
  rw [← singleton_union,← u,sdiff_union_of_subset d]

theorem forwardSum (r : History n) (Y : Space K n s) (Z : Space K n (s+1)) :
    Swap.forward n s (mark r Y) (mark r Z) = (∑ i, misses r Y Z i) / Swap.edges n s := by
  rw [Swap.forward,Swap.boundary]
  unfold misses
  rw [sum_comm (s:=univ)]
  exact congrArg (· / Swap.edges n s) (sum_congr rfl fun S h =>
    upWords h (fun T => max (mark r Y S-mark r Z T) 0))

