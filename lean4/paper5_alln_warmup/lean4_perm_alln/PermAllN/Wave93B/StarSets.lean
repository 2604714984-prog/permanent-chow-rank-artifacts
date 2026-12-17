module
public import PermAllN.Wave93B.Strong

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

def gap (t : Fin n) (B : Face n) (a : ℕ) :=
  (B.powersetCard (a-1)).image (insert t)
def good (t : Fin n) (B : Face n) (a : ℕ) := levels n a \ gap t B a

theorem is_gap {a : ℕ} {S : Face n} (ht : t ∉ B) (ha : S.card=a) :
    S ∈ gap t B a ↔ t ∈ S ∧ S.erase t ⊆ B := by
  constructor
  · intro h
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    have hu := (mem_powersetCard.mp hT).1
    exact ⟨mem_insert_self ..,by rwa [erase_insert (fun h => ht (hu h))]⟩
  rintro ⟨h,e⟩
  exact mem_image.mpr ⟨_,mem_powersetCard.mpr ⟨e,by rw [card_erase_of_mem h,ha]⟩,insert_erase h⟩

theorem is_good {a : ℕ} {S : Face n} (ht : t ∉ B) :
    S ∈ good t B a ↔ S.card = a ∧ (t ∈ S → ∃ x ∈ S, x ≠ t ∧ x ∉ B) := by
  simp only [good,mem_sdiff,levels,mem_powersetCard,subset_univ,true_and]
  refine and_congr_right fun he => ?_
  rw [is_gap ht he]
  simp only [not_and,Finset.not_subset,mem_erase]
  grind

theorem good_card {a : ℕ} (ht : t ∉ B) (ha : 0 < a) :
    (good t B a).card + B.card.choose (a-1) = n.choose a := by
  have hsub : gap t B a ⊆ levels n a := by
    intro S h
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    obtain ⟨he,hc⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_insert_of_notMem (fun h => ht (he h)),hc];omega⟩
  have hg : (gap t B a).card = B.card.choose (a-1) := by
    rw [gap,card_image_of_injOn,card_powersetCard]
    intro S hS T hT e
    have es : t ∉ S := fun h => ht ((mem_powersetCard.mp hS).1 h)
    have et : t ∉ T := fun h => ht ((mem_powersetCard.mp hT).1 h)
    simpa [es,et] using congrArg (fun A : Face n => A.erase t) e
  rw [good,← hg,card_sdiff_add_card_eq_card hsub,levels_card]

theorem is_edge (ht : t ∉ B) (hi : i ≠ j) :
    ({i,j} : Face n) ∈ good t B 2 ↔ (i=t → j ∉ B) ∧ (j=t → i ∉ B) := by
  simp [is_good ht,hi]
  grind

theorem recognize {H : Finset (Face n)} (hh : ∀ S ∈ H, S.card=2)
    (h : StarAt H t) : ∃ B : Face n, t ∉ B ∧ H=good t B 2 := by
  let B := univ.filter (fun i => i ≠ t ∧ ({t,i} : Face n) ∉ H)
  have ht : t ∉ B := by simp [B]
  refine ⟨B,ht,?_⟩
  ext S
  by_cases he : S.card = 2
  · obtain ⟨i,j,hi,rfl⟩ := card_eq_two.mp he
    rw [is_edge ht hi]
    by_cases hx : i=t
    · subst i;simp [B,hi.symm]
    by_cases hy : j=t
    · subst j;rw [pair_comm];simp [B,hi]
    simp [h i j hi hx hy,hx,hy]
  exact iff_of_false (fun e => he (hh S e)) (fun e => he ((is_good ht).mp e).1)

theorem extend {a : ℕ} {F O : Finset (Face n)} (ht : t ∉ B)
    (ha : 0 < a) (hf : good t B a ⊆ F) (hc : Covers F (good t B 2) O) :
    good t B (a+2) ⊆ O := by
  intro S hS
  obtain ⟨he,hg⟩ := (is_good ht).mp hS
  have ex : ∃ T : Face n, T ⊆ S ∧ T ∈ good t B 2 ∧ (t ∈ S → t ∈ T) := by
    by_cases hs : t ∈ S
    · obtain ⟨i,hi,hn,hy⟩ := hg hs
      exact ⟨{t,i},insert_subset_iff.mpr ⟨hs,singleton_subset_iff.mpr hi⟩,(is_edge ht hn.symm).mpr ⟨fun _ => hy,fun _ => ht⟩,by simp⟩
    obtain ⟨T,hT,ht'⟩ := exists_subset_card_eq (by omega : 2 ≤ S.card)
    exact ⟨T,hT,(is_good ht).mpr ⟨ht',fun h => (hs (hT h)).elim⟩,by tauto⟩
  obtain ⟨T,hT,ht',hu⟩ := ex
  have hd : S \ T ∈ good t B a := (is_good ht).mpr
    ⟨by rw [card_sdiff_of_subset hT,he,((is_good ht).mp ht').1];omega,
      fun h => ((mem_sdiff.mp h).2 (hu (mem_sdiff.mp h).1)).elim⟩
  simpa only [sdiff_union_of_subset hT] using hc _ (hf hd) _ ht' disjoint_sdiff_self_left

end Star

end PermAllN.Wave93B

