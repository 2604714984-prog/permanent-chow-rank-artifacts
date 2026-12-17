module

public import PermR90P5Border.CubicGrid

/-!
An alternative to counting standard monomials. Square-zero generators
permit a spanning bound and a dual independence test for surviving
products, even when their squarefree products satisfy linear relations.
-/

@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Cubic
open Finset Module

variable {α K A : Type*} [Field K] [CommRing A] [Algebra K A]

def squareSpan (K : Type*) [Field K] [Algebra K A] (v : α → A) (s : Finset α) : Submodule K A :=
  Submodule.span K (Set.range (fun u : ↥s.powerset => ∏ i ∈ u.val, v i))

theorem square_mem (K : Type*) [Field K] [Algebra K A] (v : α → A) {s u : Finset α}
    (h : u ⊆ s) : (∏ i ∈ u, v i) ∈ squareSpan K v s :=
  Submodule.subset_span ⟨⟨u,mem_powerset.mpr h⟩,rfl⟩

theorem square_one (K : Type*) [Field K] [Algebra K A] (v : α → A) (s : Finset α) :
    (1 : A) ∈ squareSpan K v s := by
  simpa using square_mem K v (empty_subset s)

theorem kill_repeat (v : α → A) (s t : Finset α) {i : α} (hs : i ∈ s) (ht : i ∈ t)
    (hi : v i ^ 2 = 0) : (∏ j ∈ s, v j) * (∏ j ∈ t, v j) = 0 := by
  classical
  rw [← mul_prod_erase _ _ hs,← mul_prod_erase _ _ ht,mul_mul_mul_comm,← sq,hi,zero_mul]

theorem square_mul (K : Type*) [Field K] [Algebra K A] (v : α → A) (s : Finset α)
    (h : ∀ i ∈ s, v i ^ 2 = 0) (x y : A) (hx : x ∈ squareSpan K v s)
    (hy : y ∈ squareSpan K v s) : x*y ∈ squareSpan K v s := by
  classical
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
    | mem y hy =>
      obtain ⟨t,rfl⟩ := hy
      have hu := mem_powerset.mp u.property
      have ht := mem_powerset.mp t.property
      by_cases hd : Disjoint u.val t.val
      · rw [← prod_union hd]
        exact square_mem K v (union_subset hu ht)
      · obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hd
        rw [kill_repeat v _ _ hi hi' (h i (hu hi))]
        exact Submodule.zero_mem _

theorem square_span_top (K : Type*) [Field K] [Algebra K A] (v : α → A) (s : Finset α)
    (h : ∀ i ∈ s, v i ^ 2 = 0) {Z : Set A} (gen : Algebra.adjoin K Z = ⊤)
    (incl : Z ⊆ (squareSpan K v s : Set A)) : squareSpan K v s = ⊤ := by
  apply top_unique
  intro a htop
  clear htop
  have ha : a ∈ Algebra.adjoin K Z := by rw [gen]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact incl ha
  | algebraMap c =>
    simpa [Algebra.smul_def] using (squareSpan K v s).smul_mem c (square_one K v s)
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | mul a b _ _ ha hb => exact square_mul K v s h a b ha hb

theorem square_independent (K : Type*) [Field K] [Algebra K A] (v : α → A) (s : Finset α)
    (h : ∀ i ∈ s, v i ^ 2 = 0) (hn : (∏ i ∈ s, v i) ≠ 0) :
    LinearIndependent K (fun t : ↥s.powerset => ∏ i ∈ t.val, v i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f hf a
  by_contra ha
  let P := univ.filter fun t => f t ≠ 0
  obtain ⟨u,hu,hm⟩ := exists_min_image P (fun t => t.val.card)
    ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have hc := congrArg (fun x => x * (∏ i ∈ s \ u.val, v i)) hf
  simp only [sum_mul,smul_mul_assoc,zero_mul] at hc
  rw [sum_eq_single_of_mem u (mem_univ _),mul_comm,prod_sdiff (mem_powerset.mp u.property)] at hc
  · exact (smul_ne_zero (mem_filter.mp hu).2 hn) hc
  · intro t _ ht
    by_cases hz : f t = 0
    · rw [hz,zero_smul]
    have hsub : ¬ t.val ⊆ u.val := fun htu =>
      ht (Subtype.ext (eq_of_subset_of_card_le htu (hm t (mem_filter.mpr ⟨mem_univ _,hz⟩))))
    obtain ⟨i,hi,hi'⟩ := not_subset.mp hsub
    have his := mem_powerset.mp t.property hi
    rw [kill_repeat v _ _ hi (mem_sdiff.mpr ⟨his,hi'⟩) (h i his),smul_zero]

structure Uniform (K : Type*) [Field K] [Algebra K A] (a : Fin 5) (z : Fin 5 → A) : Prop where
  unit : z a = 1
  square : ∀ i, i ≠ a → z i ^ 2 = 0
  gen : Algebra.adjoin K (Set.range z) = ⊤

def smallSpan (K : Type*) [Field K] [Algebra K A] (z : Fin 5 → A) :=
  Submodule.span K (Set.range z)

def rowProduct (z : Fin 5 → A) (r : Triple) := z r.1 * z r.2.1 * z r.2.2

namespace Uniform
variable {a : Fin 5} {z : Fin 5 → A} (hz : Uniform K a z)
include hz

theorem all_products : squareSpan K z (univ.erase a) = ⊤ := by
  refine square_span_top K z _ (fun i hi => hz.square i (mem_erase.mp hi).1) hz.gen ?_
  rintro _ ⟨i,rfl⟩
  by_cases hi : i = a
  · rw [hi,hz.unit]; exact square_one _ _ _
  have hs : {i} ⊆ univ.erase a := singleton_subset_iff.mpr (mem_erase.mpr ⟨hi,mem_univ _⟩)
  simpa using square_mem K z hs

theorem low_bound [Nontrivial A] :
    finrank K A ≤ 2^(finrank K (smallSpan K z) - 1) := by
  classical
  have he : LinearIndepOn K _root_.id ({1} : Set A) := by
    apply linearIndependent_unique_iff.mpr
    change (default : ({1} : Set A)).val ≠ 0
    simp
  obtain ⟨B,hB,h₁,hgen,hli⟩ := exists_linearIndepOn_id_extension he
    (Set.singleton_subset_iff.mpr (show (1 : A) ∈ Set.range z from ⟨a,hz.unit⟩))
  have hBf : B.Finite := (Set.finite_range z).subset hB
  let : Fintype B := hBf.fintype
  have hdim : finrank K (smallSpan K z) = Fintype.card B := by
    have heq : smallSpan K z = Submodule.span K B :=
      le_antisymm (Submodule.span_le.mpr hgen) (Submodule.span_mono hB)
    rw [heq]
    have hr : Set.range (fun x : B => x.val) = B := Subtype.range_coe
    have hl := finrank_span_eq_card (show LinearIndependent K (fun x : B => x.val) from hli)
    rwa [hr] at hl
  let s := B.toFinset.erase 1
  have hs : ∀ i ∈ s, (_root_.id i : A)^2 = 0 := by
    intro i hi
    obtain ⟨hne,him⟩ := mem_erase.mp hi
    obtain ⟨j,rfl⟩ := hB (Set.mem_toFinset.mp him)
    exact hz.square j (fun e => hne (e ▸ hz.unit))
  have hall : squareSpan K _root_.id s = ⊤ := by
    refine square_span_top K _root_.id s hs hz.gen (fun x hx => ?_)
    have hle : Submodule.span K B ≤ squareSpan K _root_.id s := by
      apply Submodule.span_le.mpr
      intro y hy
      by_cases hy' : y = 1
      · rw [hy']; exact square_one _ _ _
      have hy'' : {y} ⊆ s := singleton_subset_iff.mpr (mem_erase.mpr ⟨hy',Set.mem_toFinset.mpr hy⟩)
      simpa using square_mem K _root_.id hy''
    exact hle (hgen hx)
  have hsize : finrank K (squareSpan K _root_.id s) ≤ Fintype.card ↥s.powerset :=
    finrank_range_le_card _
  rw [hall,finrank_top,Fintype.card_coe,card_powerset,show s.card = Fintype.card B - 1 by
    rw [show s = B.toFinset.erase 1 from rfl,card_erase_of_mem (Set.mem_toFinset.mpr
      (h₁ (Set.mem_singleton 1))),Set.toFinset_card]] at hsize
  rwa [hdim]

variable [FiniteDimensional K A]

theorem degree_bound (hsize : finrank K A < 16) (u : Finset (Fin 5)) (hu : u ⊆ univ.erase a)
    (hprod : (∏ i ∈ u, z i) ≠ 0) : u.card ≤ 3 := by
  have hc := (square_independent K z u
    (fun i hi => hz.square i (mem_erase.mp (hu hi)).1) hprod).fintype_card_le_finrank
  rw [Fintype.card_coe,card_powerset] at hc
  by_contra! h
  have : 2^4 ≤ 2^u.card := Nat.pow_le_pow_right (by decide) h
  omega

theorem cubic_span (hsize : finrank K A < 16) :
    Submodule.span K (Set.range (rowProduct z)) = ⊤ := by
  apply top_unique
  rw [← hz.all_products]
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  change (∏ i ∈ u.val, z i) ∈ Submodule.span K (Set.range (rowProduct z))
  by_cases h : (∏ i ∈ u.val, z i) = 0
  · rw [h]; exact Submodule.zero_mem _
  have hc := hz.degree_bound hsize _ (mem_powerset.mp u.property) h
  apply Submodule.subset_span
  rcases show u.val.card = 0 ∨ u.val.card = 1 ∨ u.val.card = 2 ∨ u.val.card = 3 by omega with
    h₀|h₁|h₂|h₃
  · exact ⟨(a,a,a),by simp [card_eq_zero.mp h₀,rowProduct,hz.unit]⟩
  · obtain ⟨i,hi⟩ := card_eq_one.mp h₁
    exact ⟨(a,a,i),by simp [hi,rowProduct,hz.unit]⟩
  · obtain ⟨i,j,hij,he⟩ := card_eq_two.mp h₂
    exact ⟨(a,i,j),by simp [he,rowProduct,hz.unit,hij]⟩
  · obtain ⟨i,j,k,hij,hik,hjk,he⟩ := card_eq_three.mp h₃
    exact ⟨(i,j,k),by simp [he,rowProduct,hij,hik,hjk,mul_assoc]⟩

omit [FiniteDimensional K A] in
theorem four_low [Nontrivial A] (h : finrank K A = 5) : 4 ≤ finrank K (smallSpan K z) := by
  by_contra! hn
  have hp : 2^(finrank K (smallSpan K z) - 1) ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
  have := hz.low_bound
  omega

omit [FiniteDimensional K A] in
theorem five_low [Nontrivial A] (h : finrank K A = 10) : 5 ≤ finrank K (smallSpan K z) := by
  by_contra! hn
  have hp : 2^(finrank K (smallSpan K z) - 1) ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
  have := hz.low_bound
  omega

omit [FiniteDimensional K A] in
theorem all_low (h : ∀ i j, i ≠ a → j ≠ a → z i * z j = 0) :
    smallSpan K z = ⊤ := by
  apply top_unique
  rw [← hz.all_products]
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  change (∏ i ∈ u.val, z i) ∈ smallSpan K z
  have sub := mem_powerset.mp u.property
  by_cases h₀ : u.val.card = 0
  · rw [card_eq_zero.mp h₀,prod_empty,← hz.unit]
    exact Submodule.subset_span (Set.mem_range_self _)
  by_cases h₁ : u.val.card = 1
  · obtain ⟨i,hi⟩ := card_eq_one.mp h₁
    rw [hi,prod_singleton]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < u.val.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (u.val.erase i).card by rw [card_erase_of_mem hi]; omega)
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ _ hj,← mul_assoc,
    h i j (mem_erase.mp (sub hi)).1 (mem_erase.mp (sub (mem_erase.mp hj).2)).1, zero_mul]
  exact Submodule.zero_mem _

end Uniform
end PermR90P5Border.Bridge.Cubic

