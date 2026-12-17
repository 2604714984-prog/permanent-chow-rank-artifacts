module

public import PermExit1.F3Ones
public import PermExit1.F3Transverse

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Matrix

variable {K : Type*} [Field K] {m s q : ℕ}

def containsSum (y : Sub (Fin m) (s+1) → K) (S : Finset (Fin m)) :=
  ∑ T, if S ⊆ T.val then y T else 0

theorem downLower [CharZero K] (y : Sub (Fin m) (s+1) → K)
    (h : ∀ S : Finset (Fin m), S.card = s → containsSum y S = 0)
    (U : Finset (Fin m)) (hu : U.card ≤ s) : containsSum y U = 0 := by
  by_cases he : U.card = s
  · exact h U he
  have hg : ∑ i ∈ Uᶜ, containsSum y (insert i U) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_compl] at hi
    exact downLower y h _ (by rw [card_insert_of_notMem hi];omega)
  unfold containsSum at hg ⊢
  rw [sum_comm] at hg
  apply (mul_eq_zero.mp (show ((s+1-U.card : ℕ) : K) *
    (∑ T, if U ⊆ T.val then y T else 0) = 0 from ?_)).resolve_left
    (Nat.cast_ne_zero.mpr (by omega))
  refine Eq.trans ?_ hg
  rw [mul_sum]
  apply sum_congr rfl
  intro T _
  by_cases ht : U ⊆ T.val
  · simp only [insert_subset_iff,ht,and_true,ite_true]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have : (Uᶜ.filter fun i ↦ i ∈ T.val) = T.val \ U := by ext; simp [and_comm]
    rw [this,card_sdiff_of_subset ht,T.property]
  · simp [insert_subset_iff,ht]
termination_by s-U.card
decreasing_by rw [card_insert_of_notMem (mem_compl.mp hi)];omega

theorem downInvert [CharZero K] (y : Sub (Fin m) (s+1) → K)
    (h : ∀ S : Finset (Fin m), S.card = s → containsSum y S = 0)
    (V : Finset (Fin m)) (hv : V.card ≤ s) :
    (∑ T, if Disjoint V T.val then y T else 0) = 0 := by
  have hh (A B : Finset (Fin m)) (hs : A.card+B.card ≤ s) :
      (∑ T, if A ⊆ T.val ∧ Disjoint B T.val then y T else 0) = 0 := by
    induction B using Finset.induction_on generalizing A with
    | empty => simpa [containsSum] using downLower y h A (by simpa using hs)
    | @insert i B hi ih =>
      rw [card_insert_of_notMem hi] at hs
      have h1 := ih A (by omega)
      have h2 := ih (insert i A) (by have := card_insert_le i A; omega)
      refine Eq.trans ?_ ((congrArg₂ (· - ·) h1 h2).trans (sub_zero _))
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro T _
      simp only [insert_subset_iff,disjoint_insert_left]
      split_ifs <;> first | exact (sub_zero _).symm | exact (sub_self _).symm | grind
  simpa using hh ∅ V (by simpa)

def invFact (α : Aux q s) : K := ∏ a, (α.val.count a).factorial

def divided (x : Fin q → K) (α : Aux q s) : K :=
  (α.val.map x).prod / invFact α

theorem invFact_ne [CharZero K] (α : Aux q s) : (invFact α : K) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem divided_cons [CharZero K] (x : Fin q → K) (a : Fin q) (β : Aux q s) :
    (↑((Sym.cons a β).val.count a) : K) * divided x (Sym.cons a β) = x a * divided x β := by
  have hc : (Sym.cons a β).val = a ::ₘ β.val := rfl
  have h : (invFact (Sym.cons a β) : K) =
      ((β.val.count a : K)+1) * (invFact β : K) := by
    unfold invFact
    rw [← prod_erase_mul _ _ (mem_univ a),← prod_erase_mul univ
      (fun i ↦ ((β.val.count i).factorial : K)) (mem_univ a)]
    have he : (∏ i ∈ univ.erase a, (((Sym.cons a β).val.count i).factorial : K)) =
        ∏ i ∈ univ.erase a, ((β.val.count i).factorial : K) := by
      apply prod_congr rfl
      intro i hi
      rw [hc,Multiset.count_cons,ite_eq_right (mem_erase.mp hi).1,add_zero]
    rw [he,hc,Multiset.count_cons_self,Nat.factorial_succ]
    push_cast
    ring
  have hu : (β.val.count a : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (β.val.count a)
  rw [divided,divided,h,hc,Multiset.count_cons_self,Multiset.map_cons,
    Multiset.prod_cons,Nat.cast_add,Nat.cast_one]
  field_simp


abbrev Col (m s q : ℕ) := Sub (Fin m) s × Aux q (s+1)
abbrev Row (m s q : ℕ) := Sub (Fin m) (s+1) × Aux q s

def addEntry (z : Fin m → K) (T : Sub (Fin m) (s+1)) (S : Sub (Fin m) s) :=
  ∑ i ∈ S.valᶜ, if T.val = insert i S.val then z i else 0

theorem pointApply [CharZero K] (l : Matrix (Fin m) (Fin q) K)
    (S : Sub (Fin m) s) (T : Sub (Fin m) (s+1)) (x : Fin q → K) (β : Aux q s) :
    (∑ α : Aux q (s+1), Adj s l (T,β) (S,α) * divided x α) =
    addEntry (l *ᵥ x) T S * divided x β := by
  unfold addEntry
  simp only [Adj,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  have ha (i : Fin m) :
      (∑ α : Aux q (s+1), ∑ a : Fin q,
        (if T.val = insert i S.val ∧ α.val = a ::ₘ β.val then
          (α.val.count a : K) * l i a else 0) * divided x α) =
      if T.val = insert i S.val then (l *ᵥ x) i * divided x β else 0 := by
    rw [sum_comm]
    by_cases he : T.val = insert i S.val
    · rw [ite_eq_left he,Matrix.mulVec,dotProduct,sum_mul]
      apply sum_congr rfl
      intro a _
      rw [Fintype.sum_eq_single (Sym.cons a β)]
      · rw [ite_eq_left ⟨he,rfl⟩,mul_right_comm,divided_cons]
        ring
      · intro α hn
        rw [ite_eq_right (fun h ↦ hn (Subtype.ext h.2)),zero_mul]
    · simp [he]
  simp_rw [ha]
  simp [ite_mul]

theorem divided_entry [CharZero K] (l : Matrix (Fin m) (Fin q) K)
    (S : Sub (Fin m) s) (T : Sub (Fin m) (s+1)) (x : Fin q → K) (β : Aux q s) :
    (∏ i ∈ S.val, (l *ᵥ x) i) *
      (∑ α : Aux q (s+1), Adj s l (T,β) (S,α) * divided x α) =
    if S.val ⊆ T.val then (∏ i ∈ T.val, (l *ᵥ x) i) * divided x β else 0 := by
  rw [pointApply,addEntry,sum_mul]
  simp only [ite_mul,zero_mul]
  by_cases ht : S.val ⊆ T.val
  · rw [ite_eq_left ht]
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (T.val \ S.val).card = 1 by
      rw [card_sdiff_of_subset ht,T.property,S.property];omega)
    have hu : i ∈ T.val \ S.val := hi.symm ▸ mem_singleton_self _
    have he : T.val = insert i S.val := by
      rw [← sdiff_union_of_subset ht,hi,singleton_union]
    rw [sum_eq_single i]
    · rw [ite_eq_left he,he,prod_insert (mem_sdiff.mp hu).2]
      ring
    · intro j hj ne
      apply ite_eq_right
      intro h
      apply ne
      apply mem_singleton.mp
      rw [← hi]
      exact mem_sdiff.mpr ⟨h.symm ▸ mem_insert_self _ _,mem_compl.mp hj⟩
    · exact fun h ↦ (h (mem_compl.mpr (mem_sdiff.mp hu).2)).elim
  · rw [ite_eq_right ht,sum_eq_zero,mul_zero]
    intro i _
    apply ite_eq_right
    intro he
    exact ht (he.symm ▸ subset_insert _ _)


def evalDiv (f : Row m s q → K) (T : Sub (Fin m) (s+1)) (x : Fin q → K) :=
  ∑ β : Aux q s, f (T,β) * divided x β

theorem evaluatedRows [CharZero K] (l : Matrix (Fin m) (Fin q) K)
    (f : Row m s q → K) (hf : f ᵥ* Adj s l = 0) (x : Fin q → K)
    (S : Finset (Fin m)) (hs : S.card = s) :
    containsSum (fun T ↦ (∏ i ∈ T.val, (l *ᵥ x) i) * evalDiv f T x) S = 0 := by
  let A : Sub (Fin m) s := ⟨S,hs⟩
  let z := l *ᵥ x
  have e : (∑ a : Row m s q, f a *
      ((∏ i ∈ S, z i) * ∑ α : Aux q (s+1), Adj s l a (A,α) * divided x α)) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro α _
    have ha : (∑ a, f a * Adj s l a (A,α)) = 0 := congrFun hf (A,α)
    refine Eq.trans ?_ (show ((∏ i ∈ S, z i) * divided x α) *
      (∑ a, f a * Adj s l a (A,α)) = 0 by rw [ha,mul_zero])
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [Fintype.sum_prod_type] at e
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro T _
  change (if A.val ⊆ T.val then _ else _) = ∑ β, f (T,β) *
    ((∏ i ∈ A.val, (l *ᵥ x) i) * ∑ α, Adj s l (T,β) (A,α) * divided x α)
  simp_rw [divided_entry]
  by_cases ht : A.val ⊆ T.val
  · simp only [ite_eq_left ht,evalDiv,mul_sum]
    apply sum_congr rfl
    intros
    ring
  · simp [ht]


theorem removeRows (l : Matrix (Fin m) (Fin q) K)
    (hl : ∀ A : Sub (Fin m) q, (subsetRows A l).det ≠ 0)
    (R : Finset (Fin m)) (hr : R.card+1 = q) :
    ∃ x : Fin q → K, ∀ i, (l *ᵥ x) i = 0 ↔ i ∈ R := by
  let g := (rows l R).mulVecLin
  have hn : ¬Function.Injective g := by
    intro h
    have t := finrank_le_finrank_of_injective h
    rw [finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_coe] at t
    omega
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨x,hx,hne⟩ := hn
  refine ⟨x,fun i ↦ ⟨fun h ↦ ?_,fun hi ↦ congrFun hx ⟨i,hi⟩⟩⟩
  by_contra hi
  let A : Sub (Fin m) q := ⟨insert i R,by rwa [card_insert_of_notMem hi]⟩
  apply hl A
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x,hne,?_⟩
  funext j
  let t := rowEnum A j
  change (l *ᵥ x) t.val = 0
  rcases mem_insert.mp (show t.val ∈ insert i R from t.property) with he | hu
  · rwa [he]
  · exact congrFun hx ⟨_,hu⟩

theorem vanishedPoint [CharZero K] (l : Matrix (Fin m) (Fin q) K)
    (f : Row m s q → K) (hf : f ᵥ* Adj s l = 0) (T : Sub (Fin m) (s+1))
    (U : Finset (Fin m)) (hu : U.card = s) (hs : U ⊆ T.valᶜ)
    (x : Fin q → K) (hx : ∀ i, (l *ᵥ x) i = 0 ↔ i ∈ T.valᶜ \ U) :
    evalDiv f T x = 0 := by
  have h := downInvert _ (evaluatedRows l f hf x) U hu.le
  have hd : Disjoint U T.val := subset_compl_iff_disjoint_right.mp hs
  rw [Fintype.sum_eq_single T,ite_eq_left hd] at h
  · apply (mul_eq_zero.mp h).resolve_left
    apply prod_ne_zero_iff.mpr
    intro i hi
    simp [hx,hi]
  · intro A hA
    split
    · rename_i had
      have ht : ¬ A.val ⊆ T.val := fun H ↦ hA (Subtype.ext
        (eq_of_subset_of_card_le H (by rw [T.property,A.property])))
      obtain ⟨i,hi,hg⟩ := not_subset.mp ht
      have hh := (hx i).mpr (mem_sdiff.mpr ⟨mem_compl.mpr hg,
        fun hi' ↦ disjoint_left.mp had hi' hi⟩)
      rw [prod_eq_zero hi hh,zero_mul]
    · rfl

end PermExit1.F3
