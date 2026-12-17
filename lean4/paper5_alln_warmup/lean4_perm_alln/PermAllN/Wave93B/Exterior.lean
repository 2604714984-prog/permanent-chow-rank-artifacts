module
public import PermAllN.Wave93B.StarPoint
public import PermAllN.Wave93B.Cascade

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

open scoped FinsetFamily
variable {F O : Finset (Face n)}

def base (t : Fin n) (F : Finset (Face n)) := F.filter fun S => t ∉ S
def tip (t : Fin n) (F : Finset (Face n)) := F.filter fun S => t ∈ S
def nbr (t : Fin n) (F : Finset (Face n)) := univ.filter fun i => ({t,i} : Face n) ∈ F

theorem parts (t : Fin n) (F : Finset (Face n)) :
    (base t F).card + (tip t F).card = F.card := by
  rw [add_comm];exact card_filter_add_card_filter_not ..

theorem pair_has {S : Face n} (h : S.card=2) (ht : t ∈ S) :
    ∃ i, i ≠ t ∧ S={t,i} := by
  obtain ⟨i,j,he,rfl⟩ := card_eq_two.mp h
  rcases mem_insert.mp ht with rfl|h'
  · exact ⟨_,he.symm,rfl⟩
  obtain rfl := mem_singleton.mp h'
  exact ⟨_,he,pair_comm ..⟩

theorem nbr_sub (t : Fin n) (hf : ∀ S ∈ F, S.card=2) : nbr t F ⊆ univ.erase t := by
  intro i h
  have := hf _ (mem_filter.mp h).2
  exact mem_erase.mpr ⟨by rintro rfl;simp at this,mem_univ _⟩

theorem nbr_card (t : Fin n) (hf : ∀ S ∈ F, S.card=2) : (nbr t F).card=(tip t F).card := by
  apply card_bij (fun i _ => ({t,i} : Face n))
  · exact fun i h => mem_filter.mpr ⟨(mem_filter.mp h).2,by simp⟩
  · intro i hi j hj he
    have hne := (mem_erase.mp (nbr_sub t hf hi)).1
    have hh : i ∈ ({t,j} : Face n) := by rw [← he];simp
    simpa [hne] using hh
  intro S h
  obtain ⟨i,_,rfl⟩ := pair_has (hf _ (mem_filter.mp h).1) (mem_filter.mp h).2
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).1⟩,rfl⟩

theorem base_sub (t : Fin n) {j : ℕ} (hf : ∀ S ∈ F, S.card=j) :
    base t F ⊆ (univ.erase t).powersetCard j := by
  intro S h
  obtain ⟨hs,h⟩ := mem_filter.mp h
  exact mem_powersetCard.mpr ⟨fun i hi => mem_erase.mpr ⟨by grind,mem_univ _⟩,hf _ hs⟩

theorem outside (hn : 5 ≤ n) (ht : t ∉ B) (hf : ∀ S ∈ F, S.card=2)
    (hc : Covers F (good t B 2) O) :
    cascade (n-1) (n-1-2) (n-1-4) (base t F).card ≤ (base t O).card := by
  let R := univ.erase t
  have hr : R.card=n-1 := by simp [R]
  let C := (base t F).image (fun S => R \ S)
  have ha (S) (h : S ∈ base t F) := mem_powersetCard.mp (base_sub t hf h)
  have he : C.card = (base t F).card := by
    unfold C
    rw [card_image_of_injOn]
    intro S hs T ht e
    have := congrArg (fun X => R \ X) e
    simpa only [Finset.sdiff_sdiff_eq_self (show S ⊆ R from (ha S hs).1),
      Finset.sdiff_sdiff_eq_self (show T ⊆ R from (ha T ht).1)] using this
  have hu (S) (h : S ∈ C) : S.card=n-1-2 := by
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    rw [card_sdiff_of_subset (ha _ hT).1,hr,(ha _ hT).2]
  have hm : C ⊆ R.powersetCard (n-1-2) := by
    intro S h
    refine mem_powersetCard.mpr ⟨?_,hu S h⟩
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    exact sdiff_subset
  have hd := card_le_card hm
  rw [card_powersetCard,hr] at hd
  rw [← he]
  apply (cascade_bound (Nat.sub_le n 1) (by omega : n-1-4 ≤ n-1-2) C hu hd).trans
  apply le_trans _ (card_image_le (f:=fun S => R \ S) (s:=base t O))
  apply card_le_card
  intro S h
  obtain ⟨T,hT,hs,e⟩ := mem_shadow_iterate_iff_exists_sdiff.mp h
  have hT' : T ⊆ R := (mem_powersetCard.mp (hm hT)).1
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hT
  have ha' : U ⊆ R := (ha _ hU).1
  have ht' : t ∉ R := by simp [R]
  have hh : (R \ U) \ S ∈ good t B 2 :=
    (is_good ht).mpr ⟨by omega,fun h => (ht' (hT' (mem_sdiff.mp h).1)).elim⟩
  have hb := hc _ (mem_filter.mp hU).1 _ hh
    (disjoint_left.mpr fun i hi h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 hi)
  have hz : U ∪ ((R \ U) \ S) = R \ S := by
    ext i
    have a : i ∈ U → i ∈ R := fun h => ha' h
    have b : i ∈ S → i ∈ R \ U := fun h => hs h
    simp only [mem_union,mem_sdiff] at *
    tauto
  rw [hz] at hb
  exact mem_image.mpr ⟨R \ S,mem_filter.mpr ⟨hb,fun h => ht' (mem_sdiff.mp h).1⟩,
    Finset.sdiff_sdiff_eq_self (hs.trans hT')⟩

end Star

end PermAllN.Wave93B

