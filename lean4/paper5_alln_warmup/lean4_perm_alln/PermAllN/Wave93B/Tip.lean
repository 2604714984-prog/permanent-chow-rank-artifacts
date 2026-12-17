module
public import PermAllN.Wave93B.Exterior

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {F O : Finset (Face n)}
theorem tip_count {a : ℕ} {R P : Face n} (hr : t ∉ R) (hp : P ⊆ R)
    (h : ∀ S ∈ R.powersetCard a, ∀ i ∈ S, i ∈ P → insert t S ∈ O) :
    R.card.choose a ≤ (tip t O).card + (R.card-P.card).choose a := by
  have hh : (R.powersetCard a \ (R \ P).powersetCard a).card ≤ (tip t O).card := by
    apply card_le_card_of_injOn (insert t)
    · intro S hs
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hs
      obtain ⟨hu,hc⟩ := mem_powersetCard.mp ha
      have h' : ¬ S ⊆ R \ P := fun e => hb (mem_powersetCard.mpr ⟨e,hc⟩)
      obtain ⟨i,hi,hx⟩ := Finset.not_subset.mp h'
      have he : i ∈ P := Classical.byContradiction fun h => hx (mem_sdiff.mpr ⟨hu hi,h⟩)
      exact mem_filter.mpr ⟨h S ha i hi he,mem_insert_self ..⟩
    intro S hs T ht he
    have aux (A) (h : A ∈ R.powersetCard a \ (R \ P).powersetCard a) : t ∉ A :=
      fun e => hr ((mem_powersetCard.mp (mem_sdiff.mp h).1).1 e)
    simpa [aux S hs,aux T ht] using congrArg (fun A : Face n => A.erase t) he
  have e : (R.powersetCard a).card ≤ (R.powersetCard a \ (R \ P).powersetCard a).card +
    ((R \ P).powersetCard a).card := card_le_card_sdiff_add_card
  rw [card_powersetCard,card_powersetCard,card_sdiff_of_subset hp] at e
  omega

theorem off_edge {S : Face n} (ht : t ∉ B) (hs : t ∉ S) (ha : S.card=2) :
    S ∈ good t B 2 := (is_good ht).mpr ⟨ha,fun h => (hs h).elim⟩

theorem join_tip {S : Face n} (hs : t ∉ S) (hi : i ∈ S) :
    Disjoint ({t,i} : Face n) (S.erase i) ∧ ({t,i} : Face n) ∪ S.erase i = insert t S := by
  refine ⟨disjoint_left.mpr ?_,?_⟩
  · intro k hk he
    simp at hk he;grind
  simp [insert_erase hi]

theorem tip_first (ht : t ∉ B) (hf : ∀ S ∈ F, S.card=2)
    (hc : Covers F (good t B 2) O) :
    (n-1).choose 3 ≤ (tip t O).card + (n-1-(tip t F).card).choose 3 := by
  rw [← nbr_card t hf,← show (univ.erase t).card = n-1 by simp]
  apply tip_count (notMem_erase t _) (nbr_sub t hf)
  intro S hs i hi he
  obtain ⟨hu,h3⟩ := mem_powersetCard.mp hs
  have hh : t ∉ S := fun h => notMem_erase t _ (hu h)
  obtain ⟨hd,hj⟩ := join_tip hh hi
  rw [← hj]
  exact hc _ (mem_filter.mp he).2 _ (off_edge ht
    (fun h => hh (mem_erase.mp h).2) (by rw [card_erase_of_mem hi,h3])) hd

def absent (t : Fin n) (F : Finset (Face n)) (j : ℕ) :=
  (univ.erase t).powersetCard j \ base t F

theorem absent_card {j : ℕ} (t : Fin n) (hf : ∀ S ∈ F, S.card=j) :
    (absent t F j).card = (n-1).choose j - (base t F).card := by
  rw [absent,card_sdiff_of_subset (base_sub t hf),card_powersetCard];simp

theorem tip_second {a : ℕ} (ht : t ∉ B) (hc : Covers F (good t B 2) O) :
    (n-1).choose (a+1) ≤ (tip t O).card + (n-1-B.card)*(absent t F a).card +
      B.card.choose (a+1) := by
  let R := univ.erase t
  let P := R \ B
  let E := (P ×ˢ absent t F a).image (fun w => ({t,w.1} : Face n) ∪ w.2)
  have hr : R.card=n-1 := by simp [R]
  have hb : B ⊆ R := fun x hx => mem_erase.mpr ⟨by grind,mem_univ _⟩
  have hp : P.card=n-1-B.card := by rw [show P=R \ B from rfl,card_sdiff_of_subset hb,hr]
  have he : E.card ≤ (n-1-B.card)*(absent t F a).card := by
    apply card_image_le.trans
    rw [card_product,hp]
  have hu : (tip t (O ∪ E)).card ≤ (tip t O).card + E.card := by
    apply le_trans _ (card_union_le (tip t O) E)
    apply card_le_card
    intro S hs
    obtain ⟨h,ht⟩ := mem_filter.mp hs
    exact mem_union.mpr ((mem_union.mp h).imp_left fun e => mem_filter.mpr ⟨e,ht⟩)
  have h : R.card.choose (a+1) ≤ (tip t (O ∪ E)).card + (R.card-P.card).choose (a+1) := by
    apply tip_count (notMem_erase t _) (show P ⊆ R from sdiff_subset)
    intro S hs i hi he
    obtain ⟨hu,h3⟩ := mem_powersetCard.mp hs
    have hh : t ∉ S := fun h => notMem_erase t _ (hu h)
    obtain ⟨hd,hj⟩ := join_tip hh hi
    have hit := (mem_erase.mp (mem_sdiff.mp he).1).1
    rw [← hj]
    by_cases hm : S.erase i ∈ base t F
    · apply mem_union_left
      rw [union_comm]
      exact hc _ (mem_filter.mp hm).1 _ ((is_edge ht hit.symm).mpr ⟨fun _ =>
        (mem_sdiff.mp he).2,fun _ => ht⟩) hd.symm
    apply mem_union_right
    refine mem_image.mpr ⟨(i,S.erase i),mem_product.mpr ⟨he,mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hu,by rw [card_erase_of_mem hi,h3];omega⟩,hm⟩⟩,rfl⟩
  rw [hr,hp,Nat.sub_sub_self ((card_le_card hb).trans_eq hr)] at h
  omega

end Star

end PermAllN.Wave93B

