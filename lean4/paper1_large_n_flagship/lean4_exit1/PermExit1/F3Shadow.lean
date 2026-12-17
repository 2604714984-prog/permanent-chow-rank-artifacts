module

public import PermExit1.F3Adj

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Bridge

variable {K : Type*} [Field K] {n j : ℕ}

theorem countAbove {k : ℕ} (S : Finset (Fin n)) (h : S.card ≤ k) :
    (univ.filter (fun T : Sub (Fin n) k ↦ S ⊆ T.val)).card = (n-S.card).choose (k-S.card) := by
  have e := card_filter_powersetCard_subset S univ k (subset_univ _) h
  rw [card_univ, Fintype.card_fin] at e
  rw [← e]
  apply card_bij (fun T _ ↦ T.val)
  · intro T hT
    simp [T.property,(mem_filter.mp hT).2]
  · exact fun _ _ _ _ he ↦ Subtype.ext he
  · intro T hT
    obtain ⟨ht,hs⟩ := mem_filter.mp hT
    exact ⟨⟨T,(mem_powersetCard.mp ht).2⟩,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩

theorem countBelow (S : Finset (Fin n)) (k : ℕ) :
    (univ.filter (fun T : Sub (Fin n) k ↦ T.val ⊆ S)).card = S.card.choose k := by
  rw [← card_powersetCard]
  apply card_bij (fun T _ ↦ T.val)
  · exact fun T hT ↦ mem_powersetCard.mpr ⟨(mem_filter.mp hT).2,T.property⟩
  · exact fun _ _ _ _ he ↦ Subtype.ext he
  · intro T hT
    obtain ⟨ht,hs⟩ := mem_powersetCard.mp hT
    exact ⟨⟨T,hs⟩,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩

def shadow₂ (F : Finset (Sub (Fin n) j)) :=
  univ.filter (fun T : Sub (Fin n) (j+2) ↦ ∃ A ∈ F, A.val ⊆ T.val)

theorem connected (hj : j + 2 ≤ n) (F : Finset (Sub (Fin n) j))
    (h : ∀ T ∈ shadow₂ F, ∀ B : Sub (Fin n) j, B.val ⊆ T.val → B ∈ F) :
    F = ∅ ∨ F = univ := by
  classical
  rcases eq_empty_or_nonempty F with h0 | h0
  · exact Or.inl h0
  right
  apply eq_univ_of_forall
  intro B
  obtain ⟨A,hA,hm⟩ := exists_min_image F (fun A ↦ (A.val \ B.val).card) h0
  by_cases he : A.val ⊆ B.val
  · exact (show A = B from Subtype.ext (eq_of_subset_of_card_le he
      (by rw [A.property,B.property]))) ▸ hA
  obtain ⟨a,ha,ha'⟩ := not_subset.mp he
  have hba : ¬ B.val ⊆ A.val := fun hb ↦ he ((eq_of_subset_of_card_le hb
    (by rw [A.property,B.property])).ge)
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hba
  obtain ⟨T,ht,_,hc⟩ := exists_subsuperset_card_eq (subset_univ (insert b A.val))
    (show (insert b A.val).card ≤ j+2 by rw [card_insert_of_notMem hb', A.property]; omega)
    (by simpa)
  have hs : (⟨T,hc⟩ : Sub (Fin n) (j+2)) ∈ shadow₂ F :=
    mem_filter.mpr ⟨mem_univ _,A,hA,(subset_insert _ _).trans ht⟩
  let C : Sub (Fin n) j := ⟨insert b (A.val.erase a), by
    rw [card_insert_of_notMem (fun e ↦ hb' (mem_of_mem_erase e)), card_erase_add_one ha, A.property]⟩
  have hC := h _ hs C ((insert_subset_insert b (erase_subset a A.val)).trans ht)
  have lt : C.val \ B.val ⊂ A.val \ B.val := by
    constructor
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      rcases mem_insert.mp hx with rfl | hh
      · exact (hx' hb).elim
      exact mem_sdiff.mpr ⟨mem_of_mem_erase hh,hx'⟩
    · intro le
      have hx := (mem_sdiff.mp (le (mem_sdiff.mpr ⟨ha,ha'⟩))).1
      rcases mem_insert.mp hx with e | e
      · exact ha' (e.symm ▸ hb)
      exact notMem_erase _ _ e
  exact (not_lt.mpr (hm C hC) (card_lt_card lt)).elim

theorem doubleShadow (hj : j+2 ≤ n) (F : Finset (Sub (Fin n) j)) :
    F.card * (n-j).choose 2 ≤ (shadow₂ F).card * (j+2).choose 2 ∧
    (F.card * (n-j).choose 2 = (shadow₂ F).card * (j+2).choose 2 → F = ∅ ∨ F = univ) := by
  let D (T : Sub (Fin n) (j+2)) := F.filter (fun A ↦ A.val ⊆ T.val)
  have hs : ∑ T ∈ shadow₂ F, (D T).card = F.card * (n-j).choose 2 := by
    simp only [D, card_filter]
    rw [sum_comm]
    refine (sum_congr rfl (g := fun _ ↦ (n-j).choose 2) ?_).trans ?_
    · intro A hA
      rw [← card_filter]
      have e : (shadow₂ F).filter (fun T ↦ A.val ⊆ T.val) =
          univ.filter (fun T : Sub (Fin n) (j+2) ↦ A.val ⊆ T.val) := by
        ext T
        simp only [shadow₂, mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun h ↦ ⟨⟨A,hA,h⟩,h⟩⟩
      rw [e, countAbove _ (by rw [A.property]; omega), A.property, Nat.add_sub_cancel_left]
    · simp
  have hl (T : Sub (Fin n) (j+2)) : (D T).card ≤ (j+2).choose 2 := by
    have e := countBelow T.val j
    rw [T.property, ← Nat.choose_symm (by omega : j ≤ j+2), Nat.add_sub_cancel_left] at e
    rw [← e]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  rw [← hs, ← smul_eq_mul, ← sum_const]
  refine ⟨sum_le_sum (fun T _ ↦ hl T), fun he ↦ connected hj F ?_⟩
  intro T ht A ha
  have he' := (sum_eq_sum_iff_of_le (fun T (_ : T ∈ shadow₂ F) ↦ hl T)).mp he T ht
  have e := countBelow T.val j
  rw [T.property, ← Nat.choose_symm (by omega : j ≤ j+2), Nat.add_sub_cancel_left] at e
  have heq := eq_of_subset_of_card_le (filter_subset_filter (fun S : Sub (Fin n) j ↦ S.val ⊆ T.val)
    (subset_univ F)) (e.trans he'.symm).le
  have hA : A ∈ D T := by unfold D; rw [heq]; exact mem_filter.mpr ⟨mem_univ A,ha⟩
  exact (mem_filter.mp hA).1

end PermExit1.F3
