module

public import PermExit1P2.QuadRank

@[expose] public section
noncomputable section
namespace Perm86.P2.Quad
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {src : P2NumericInterface} {e : EndPlan src}

theorem pairSize (F : Finset (Edge n)) (S B : Flags n)
    (h : ∀ A ∈ F, ∃ i ∈ S, ∃ j ∈ B, A.val = {i,j}) : F.card ≤ S.card*B.card := by
  have g : F.image Subtype.val ⊆ (S ×ˢ B).image (fun t => ({t.1,t.2} : Flags n)) := by
    intro T ht
    obtain ⟨A,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,j,hj,eq⟩ := h A ha
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,eq.symm⟩
  have a := (card_le_card g).trans card_image_le
  rwa [card_image_of_injective _ Subtype.val_injective,card_product] at a

theorem partner (A : Edge n) {i : Fin n} (hi : i ∈ A.val) :
    ∃ j, i ≠ j ∧ A.val = {i,j} := by
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (A.val.erase i).card = 1 by
    rw [card_erase_of_mem hi,A.property])
  exact ⟨j,fun h => notMem_erase i A.val (by rw [hj,h];simp),
    (insert_erase hi).symm.trans (congrArg (insert i) hj)⟩

theorem cleanLoss (V : Space K n 2) (R : Flags n) : dim V-dim (clean V R) ≤ R.card*(n:ℝ) := by
  let F := meets univ R
  have h : F.card ≤ R.card*n := by
    have g : F.card ≤ R.card*(univ : Flags n).card := by
      apply pairSize
      intro A ha
      obtain ⟨i,hi,hr⟩ := (mem_filter.mp ha).2
      obtain ⟨j,_,hj⟩ := partner A hi
      exact ⟨i,hr,j,mem_univ _,hj⟩
    simpa using g
  have k : finrank K (V.map (view K F)) ≤ F.card :=
    (finrank_le _).trans_eq (by rw [finrank_pi,Fintype.card_coe])
  have d : dim (V.map (view K F)) ≤ R.card*(n:ℝ) := by unfold dim;exact_mod_cast k.trans h
  unfold clean
  linarith only [rankOfMap (view K F) V,d]

theorem projectionCost (V : Space K n 2) (U H S : Flags n) :
    rank V (meets U (H ∪ S)) ≤ rank V (meets U H)+rank (retain V (U \ H)) (meets (U \ H) S) := by
  apply le_trans _ (add_le_add le_rfl (rankProject V _ _ (filter_subset _ _)))
  apply le_trans _ (rankJoin V _ _)
  apply rankMono
  intro A h
  simp only [meets,inside,mem_filter,mem_univ,true_and,mem_union] at h ⊢
  by_cases g : ∃ i ∈ A.val, i ∈ H
  · exact Or.inl ⟨h.1,g⟩
  right
  push Not at g
  obtain ⟨i,hi,hj⟩ := h.2
  exact ⟨fun j hj => mem_sdiff.mpr ⟨h.1 hj,g j hj⟩,i,hi,hj.resolve_left (g i hi)⟩

theorem cleanRank (V : Space K n 2) (R U : Flags n) {F : Finset (Edge n)}
    (h : F ⊆ inside U) :
    rank V F ≤ rank (retain (clean V R) U) F+R.card*(n:ℝ) :=
  (rankRestrict (show clean V R ≤ V from inf_le_left) F).trans
    (add_le_add (rankProject _ U F h) (cleanLoss V R))

