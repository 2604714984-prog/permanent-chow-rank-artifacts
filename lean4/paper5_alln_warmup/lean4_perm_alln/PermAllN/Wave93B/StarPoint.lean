module
public import PermAllN.Wave93B.StarSets

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {F O : Finset (Face n)}

def pts (F : Finset (Face n)) := univ.filter fun x => ({x} : Face n) ∈ F
@[simp] theorem mem_pts : i ∈ pts F ↔ ({i} : Face n) ∈ F := by simp [pts]

theorem pt_card (hf : ∀ S ∈ F, S.card=1) : (pts F).card=F.card := by
  apply card_bij (fun x _ => {x})
  · exact fun _ h => mem_pts.mp h
  · simp
  intro S h
  obtain ⟨x,rfl⟩ := card_eq_one.mp (hf S h)
  exact ⟨x,mem_pts.mpr h,rfl⟩

theorem hit (ht : t ∉ B) (hc : Covers F (good t B 2) O)
    {S : Face n} (he : S.card=3) (hi : i ∈ S) (h : i ∈ pts F)
    (hg : t ∈ S.erase i → ∃ x ∈ S.erase i, x ≠ t ∧ x ∉ B) : S ∈ O := by
  have hh : S.erase i ∈ good t B 2 :=
    (is_good ht).mpr ⟨by rw [card_erase_of_mem hi,he],hg⟩
  simpa [insert_erase hi] using hc {i} (mem_pts.mp h) _ hh (by simp)

theorem line_basic (ht : t ∉ B) (hc : Covers F (good t B 2) O)
    (hf : ∀ S ∈ F, S.card=1) (he : t ∈ pts F) :
    n.choose 3 ≤ O.card+(n-F.card).choose 3 := by
  have hs : levels n 3 ⊆ O ∪ ((pts F)ᶜ.powersetCard 3) := by
    intro S h
    have h3 := (mem_powersetCard.mp h).2
    by_cases h' : t ∈ S
    · exact mem_union_left _ (hit ht hc h3 h' he (by simp))
    by_cases hx : S ⊆ (pts F)ᶜ
    · exact mem_union_right _ (mem_powersetCard.mpr ⟨hx,h3⟩)
    obtain ⟨i,hi,hx⟩ := Finset.not_subset.mp hx
    exact mem_union_left _ (hit ht hc h3 hi (by simpa using hx)
      fun h => (h' (mem_erase.mp h).2).elim)
  have e := (card_le_card hs).trans (card_union_le ..)
  simpa only [levels_card,card_powersetCard,card_compl,pt_card hf,Fintype.card_fin] using e

theorem line_off (ht : t ∉ B) (hc : Covers F (good t B 2) O)
    (hf : ∀ S ∈ F, S.card=1) (he : t ∉ pts F) :
    (n-1).choose 3 ≤ O.card+(n-(F.card+1)).choose 3 := by
  have hs : (univ.erase t).powersetCard 3 ⊆ O ∪ ((insert t (pts F))ᶜ.powersetCard 3) := by
    intro S h
    obtain ⟨ha,h3⟩ := mem_powersetCard.mp h
    by_cases hx : S ⊆ (insert t (pts F))ᶜ
    · exact mem_union_right _ (mem_powersetCard.mpr ⟨hx,h3⟩)
    obtain ⟨i,hi,hx⟩ := Finset.not_subset.mp hx
    exact mem_union_left _ (hit ht hc h3 hi (by simpa [(mem_erase.mp (ha hi)).1] using hx)
      fun h => ((mem_erase.mp (ha (mem_erase.mp h).2)).1 rfl).elim)
  have e := (card_le_card hs).trans (card_union_le ..)
  simpa [card_compl,pt_card hf,he,Nat.sub_add_eq] using e

theorem line_one (ht : t ∉ B) (hc : Covers F (good t B 2) O)
    (hf : ∀ S ∈ F, S.card=1) (he : t ∉ pts F) (hz : F.card+2=n) :
    (good t B 3).card ≤ O.card+(n-2) := by
  have hmiss : ((insert t (pts F))ᶜ : Face n).card = 1 := by simp [card_compl,pt_card hf,he];omega
  obtain ⟨u,hu⟩ := card_eq_one.mp hmiss
  have hv (j) (h : j ≠ t) (hj : j ∉ pts F) : j=u :=
    mem_singleton.mp (hu ▸ (show j ∈ (insert t (pts F))ᶜ by simp [h,hj]) : j ∈ ({u} : Face n))
  have hut : u ≠ t := by
    have h : u ∈ (insert t (pts F))ᶜ := by rw [hu];simp
    simp at h;exact h.1
  let R : Face n := {t,u}
  have hr : R.card=2 := by simp [R,hut.symm]
  have hsub : good t B 3 \ O ⊆ (Rᶜ.powersetCard 1).image (fun x => R ∪ x) := by
    intro S h
    obtain ⟨hg,ho⟩ := mem_sdiff.mp h
    obtain ⟨h3,hn⟩ := (is_good ht).mp hg
    have hts : t ∈ S := by
      by_contra h'
      have e : S ⊆ ({u} : Face n) := by
        intro x hx
        apply mem_singleton.mpr
        exact hv x (by grind) (fun e => ho (hit ht hc h3 hx e (fun h => (h' (mem_erase.mp h).2).elim)))
      have := card_le_card e
      rw [card_singleton] at this;omega
    obtain ⟨i,hi,hit',hb⟩ := hn hts
    have he : ({t,i} : Face n) ⊆ S := insert_subset_iff.mpr ⟨hts,singleton_subset_iff.mpr hi⟩
    have hx : (S \ {t,i}).card=1 := by rw [card_sdiff_of_subset he,h3];simp [hit'.symm]
    obtain ⟨j,hj⟩ := card_eq_one.mp hx
    have hj' : j ∈ S \ {t,i} := by rw [hj];simp
    simp at hj'
    have hju := hv j hj'.2.1 (fun e => ho (hit ht hc h3 hj'.1 e fun _ =>
      ⟨i,mem_erase.mpr ⟨Ne.symm hj'.2.2,hi⟩,hit',hb⟩))
    have hrs : R ⊆ S := insert_subset_iff.mpr ⟨hts,singleton_subset_iff.mpr (hju ▸ hj'.1)⟩
    exact mem_image.mpr ⟨S \ R,mem_powersetCard.mpr
      ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,by rw [card_sdiff_of_subset hrs,h3,hr]⟩,
      union_sdiff_of_subset hrs⟩
  have e := (card_le_card hsub).trans card_image_le
  rw [card_powersetCard,Nat.choose_one_right,card_compl,Fintype.card_fin,hr] at e
  have : (good t B 3).card ≤ (good t B 3 \ O).card + O.card := card_le_card_sdiff_add_card
  omega


theorem line_numeric {f o c p q : ℕ}
    (hn : (n=11 ∧ p=14 ∧ q=1) ∨ (n=12 ∧ p=197 ∧ q=11))
    (hc : c+Nat.choose 8 2 = n.choose 3)
    (hf : f ≤ n) (hg : q*o < p*f)
    (h : n.choose 3 ≤ o+(n-f).choose 3 ∨
      ((n-1).choose 3 ≤ o+(n-(f+1)).choose 3 ∧ (f+2=n → c ≤ o+(n-2)) ∧ f<n)) :
    f+1=n ∧ ¬n.choose 3 ≤ o+(n-f).choose 3 := by
  rcases hn with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> interval_cases f <;>
    norm_num [Nat.choose] at h hc ⊢ <;> omega

theorem point_failure {p q : ℕ}
    (hn : (n=11 ∧ p=14 ∧ q=1) ∨ (n=12 ∧ p=197 ∧ q=11))
    (ht : t ∉ B) (hb : B.card=8) (hf : ∀ S ∈ F, S.card=1)
    (hc : Covers F (good t B 2) O) (hg : q*O.card < p*F.card) :
    F = good t B 1 ∧ F.card+1=n := by
  have hf' := card_le_univ (pts F)
  rw [pt_card hf,Fintype.card_fin] at hf'
  have hd := good_card ht (by decide : 0 < 3)
  rw [hb] at hd
  have he := line_numeric hn hd hf' hg (by
    by_cases h : t ∈ pts F
    · exact .inl (line_basic ht hc hf h)
    have e := card_le_univ (insert t (pts F))
    rw [card_insert_of_notMem h,pt_card hf,Fintype.card_fin] at e
    exact .inr ⟨line_off ht hc hf h,line_one ht hc hf h,e⟩)
  refine ⟨eq_of_subset_of_card_le ?_ ?_,he.1⟩
  · intro S hs
    obtain ⟨i,rfl⟩ := card_eq_one.mp (hf S hs)
    exact (is_good ht).mpr ⟨card_singleton _,fun h =>
      (he.2 (line_basic ht hc hf (mem_pts.mpr ((mem_singleton.mp h).symm ▸ hs)))).elim⟩
  have := good_card ht (by decide : 0 < 1)
  rw [Nat.choose_one_right,show 1-1=0 by rfl,Nat.choose_zero_right] at this
  omega

end Star

end PermAllN.Wave93B

