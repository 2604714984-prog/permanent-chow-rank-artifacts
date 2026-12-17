module

public import PermR90P5Border.GridDifferential
public import PermR90P5Border.BoardShadow
public import Mathlib.Combinatorics.Colex

/-!
The double shadow needs only a leading-coordinate argument.  In the
subpermanent bases, each individual derivative deletes the same row and
column from every contributing board. The additive order is preserved,
so the proof works even before taking a torus-fixed specialization.
-/

@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Expansion Finset LinearMap Module
variable {K : Type*} [Field K] {d m : ℕ}

namespace Heads
variable {α : Type*} [Fintype α]

open scoped Classical in
def pivots (w : α → ℕ) (E : Submodule K (α → K)) :=
  univ.filter fun i => ∃ x ∈ E, x i ≠ 0 ∧ ∀ j, w i < w j → x j = 0

theorem mem_pivots (w : α → ℕ) (E : Submodule K (α → K)) (i : α) :
    i ∈ pivots w E ↔ ∃ x ∈ E, x i ≠ 0 ∧ ∀ j, w i < w j → x j = 0 := by
  classical
  simp [pivots]

theorem card_pivots {w : α → ℕ} (hw : Function.Injective w) (E : Submodule K (α → K)) :
    (pivots w E).card = finrank K E := by
  classical
  induction hn : finrank K E using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases he : E = ⊥
    · subst E
      simp [pivots,← hn]
    obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hv0
    let s := univ.filter fun j => ∃ x ∈ E, x j ≠ 0
    have hs : s.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,v,hv,ha⟩⟩
    obtain ⟨i,hi,hm⟩ := exists_max_image s w hs
    obtain ⟨u,hu,hu0⟩ := (mem_filter.mp hi).2
    have hp : i ∈ pivots w E := by
      apply (mem_pivots _ _ _).mpr
      refine ⟨u,hu,hu0,fun j hj => ?_⟩
      by_contra h
      exact hj.not_ge (hm j (mem_filter.mpr ⟨mem_univ _,u,hu,h⟩))
    let N := E ⊓ ker (LinearMap.proj i)
    have hN : finrank K N + 1 = n := by
      rw [← hn]
      exact drop_dimension E i (E.smul_mem (u i)⁻¹ hu) (inv_mul_cancel₀ hu0)
    have heq : pivots w N = (pivots w E).erase i := by
      ext j
      rw [mem_erase,mem_pivots,mem_pivots]
      constructor
      · rintro ⟨x,⟨hx,hxi⟩,hne,h⟩
        exact ⟨fun he => hne (he.symm ▸ (mem_ker.mp hxi : x i = 0)),x,hx,hne,h⟩
      · rintro ⟨hne,x,hx,hxj,h⟩
        have hji := hm j (mem_filter.mpr ⟨mem_univ _,x,hx,hxj⟩)
        exact ⟨x,⟨hx, mem_ker.mpr (h i (lt_of_le_of_ne hji (hw.ne hne)))⟩,hxj,h⟩
    rw [← card_erase_add_one hp, ← heq, ih _ (show finrank K N < n by omega) N rfl]
    exact hN

def rowWeight (r : Finset (Fin 5)) : ℕ := ∑ i ∈ r, 2^i.val

theorem rowWeight_injective : Function.Injective rowWeight := by
  intro r s h
  apply Finset.map_injective Fin.valEmbedding
  apply Finset.geomSum_injective (n := 2) le_rfl
  simp only [sum_map]
  exact h

theorem rowWeight_le (r : Finset (Fin 5)) : rowWeight r ≤ 31 := by
  have h : rowWeight r ≤ rowWeight univ := sum_le_sum_of_subset (subset_univ r)
  have he : rowWeight univ = 31 := by
    simp [rowWeight,Fin.sum_univ_succ]
  exact h.trans he.le

def weight (p : Boards 5 d) := rowWeight p.1.val + 32 * rowWeight p.2.val

theorem weight_injective (d : ℕ) : Function.Injective (weight (d := d)) := by
  intro p q h
  unfold weight at h
  have hp := rowWeight_le p.1.val
  have hq := rowWeight_le q.1.val
  exact Prod.ext (Subtype.ext (rowWeight_injective (by omega)))
    (Subtype.ext (rowWeight_injective (by omega)))

def expansion (K : Type*) [Field K] (d : ℕ) :
    (Boards 5 d → K) →ₗ[K] (Grid 5 → K) :=
  Fintype.linearCombination K (frontVec K)

theorem expansion_injective (K : Type*) [Field K] (d : ℕ) :
    Function.Injective (expansion K d) := by
  rw [← ker_eq_bot,ker_eq_bot']
  intro x hx
  apply funext
  exact Fintype.linearIndependent_iff.mp (front_independent K 5 d) x
    (by simpa only [expansion,Fintype.linearCombination_apply] using hx)

def family (E : Submodule K (Grid 5 → K)) (d : ℕ) :=
  pivots weight (E.comap (expansion K d))

theorem card_family (E : Submodule K (Grid 5 → K)) (d : ℕ) :
    (family E d).card = hit E (polarW K 5 d) := by
  rw [family,card_pivots (weight_injective d),
    (Submodule.equivMapOfInjective (expansion K d) (expansion_injective K d) _).finrank_eq,
    Submodule.map_comap_eq,expansion,Fintype.range_linearCombination,inf_comm]
  rfl

def Deletes (g : Cell 5) (b : Boards 5 3) (a : Boards 5 2) : Prop :=
  g.1 ∈ b.1.val ∧ g.2 ∈ b.2.val ∧ b.1.val.erase g.1 = a.1.val ∧ b.2.val.erase g.2 = a.2.val

theorem deletes_exists (a : Boards 5 2) (b : Boards 5 3) (h : a.1.val ⊆ b.1.val)
    (h' : a.2.val ⊆ b.2.val) : ∃ g, Deletes g b a := by
  obtain ⟨i,hi,he⟩ := exists_eq_insert_iff.mpr ⟨h,by rw [a.1.property,b.1.property]⟩
  obtain ⟨j,hj,hf⟩ := exists_eq_insert_iff.mpr ⟨h',by rw [a.2.property,b.2.property]⟩
  refine ⟨(i,j), ?_⟩
  simp only [Deletes,← he,← hf,mem_insert_self,erase_insert hi,erase_insert hj,and_self]

theorem deletes_unique {g : Cell 5} {a : Boards 5 2} {b b' : Boards 5 3}
    (h : Deletes g b a) (h' : Deletes g b' a) : b = b' := by
  obtain ⟨hj,hk,h₁,h₂⟩ := h
  obtain ⟨hj',hk',h₁',h₂'⟩ := h'
  apply Prod.ext
  · apply Subtype.ext
    rw [← insert_erase hj,← insert_erase hj',h₁,h₁']
  · apply Subtype.ext
    rw [← insert_erase hk,← insert_erase hk',h₂,h₂']

theorem weight_deletes {g : Cell 5} {a : Boards 5 2} {b : Boards 5 3} (h : Deletes g b a) :
    weight b = weight a + (2^g.1.val + 32*2^g.2.val) := by
  obtain ⟨hj,hk,h₁,h₂⟩ := h
  unfold weight rowWeight
  rw [← h₁,← h₂,← sum_erase_add b.1.val _ hj,← sum_erase_add b.2.val _ hk]
  ring

open scoped Classical in
def coeffD (g : Cell 5) (x : Boards 5 3 → K) (a : Boards 5 2) : K :=
  ∑ b, if Deletes g b a then 6*x b else 0

theorem coeffD_entry {g : Cell 5} {a : Boards 5 2} {b : Boards 5 3} (h : Deletes g b a)
    (x : Boards 5 3 → K) : coeffD g x a = 6*x b := by
  unfold coeffD
  rw [sum_eq_single_of_mem b (mem_univ _),ite_eq_left h]
  intro b' _ hb'
  exact ite_eq_right (fun he => hb' (deletes_unique he h))

open scoped Classical in
theorem board_expansion (K : Type*) [Field K] (g : Cell 5) (b : Boards 5 3) (t : K) :
    t • gridD K g (frontVec K b) = ∑ a : Boards 5 2,
      (if Deletes g b a then 6*t else (0 : K)) • frontVec K a := by
  rw [frontVec,diff_board]
  split
  · rename_i h
    let a : Boards 5 2 :=
      (⟨b.1.val.erase g.1,by rw [card_erase_of_mem h.1,b.1.property]⟩,
       ⟨b.2.val.erase g.2,by rw [card_erase_of_mem h.2,b.2.property]⟩)
    have ha : Deletes g b a := ⟨h.1,h.2,rfl,rfl⟩
    rw [sum_eq_single_of_mem a (mem_univ _),ite_eq_left ha,smul_smul,mul_comm]
    · rfl
    intro a' _ hne
    have hn : ¬ Deletes g b a' := fun ht =>
      hne (Prod.ext (Subtype.ext ht.2.2.1.symm) (Subtype.ext ht.2.2.2.symm))
    rw [ite_eq_right hn,zero_smul]
  · rename_i h
    rw [smul_zero]
    symm
    apply sum_eq_zero
    intro a _
    rw [ite_eq_right (show ¬ Deletes g b a from fun ht => h ⟨ht.1,ht.2.1⟩),zero_smul]

theorem diff_expansion (g : Cell 5) (x : Boards 5 3 → K) :
    gridD K g (expansion K 3 x) = expansion K 2 (coeffD g x) := by
  simp only [expansion,Fintype.linearCombination_apply,map_sum,map_smul,board_expansion,
    coeffD,Finset.sum_smul]
  rw [sum_comm]

theorem family_closed [CharZero K] (E G : Submodule K (Grid 5 → K))
    (h : ∀ g, ∀ f ∈ G, gridD K g f ∈ E) (b : Boards 5 3) (hb : b ∈ family G 3)
    (a : Boards 5 2) (h₁ : a.1.val ⊆ b.1.val) (h₂ : a.2.val ⊆ b.2.val) :
    a ∈ family E 2 := by
  obtain ⟨g,hg⟩ := deletes_exists a b h₁ h₂
  obtain ⟨x,hx,hxb,hm⟩ := (mem_pivots _ _ _).mp hb
  apply (mem_pivots _ _ _).mpr
  refine ⟨coeffD g x, ?_, ?_, ?_⟩
  · change expansion K 2 (coeffD g x) ∈ E
    rw [← diff_expansion]
    exact h _ _ hx
  · rw [coeffD_entry hg]
    exact mul_ne_zero (by norm_num) hxb
  · intro a' ha'
    apply sum_eq_zero
    intro b' _
    split
    · rename_i hg'
      have hw : weight b < weight b' := by
        rw [weight_deletes hg,weight_deletes hg']
        exact Nat.add_lt_add_right ha' _
      rw [hm b' hw,mul_zero]
    · rfl

end Heads

/-- Fiber bound on the actual intersections, without assuming a coordinate
basis for either one. The two pivot sets use the same additive order. -/
theorem differential_shadow [CharZero K] (E G : Submodule K (Grid 5 → K))
    (h : ∀ g, ∀ f ∈ G, gridD K g f ∈ E) :
    Five.FibreBound (hit E (polarW K 5 2)) (hit G (polarW K 5 3)) := by
  rw [← Heads.card_family, ← Heads.card_family]
  exact board_shadow _ _ (Heads.family_closed E G h)

theorem batch_shadow (T : Table K 5 m) (O : ValuationSubring K)
    [CharZero (IsLocalRing.ResidueField O)] (I : Finset (Fin m)) :
    Five.FibreBound (hits T O 2 I) (hits T O 3 I) :=
  differential_shadow _ _ (diff_batch T O I)

end PermR90P5Border.Bridge

