module
public import PermAllN.Wave93.Growth
public import Mathlib.Combinatorics.SetFamily.KruskalKatona

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

open Finset.Colex
open scoped FinsetFamily

theorem segment {k r} (hr : r ≤ n.choose k) :
    ∃ C : Finset (Face n), IsInitSeg C k ∧ C.card = r := by
  induction r with
  | zero => exact ⟨∅,isInitSeg_empty,rfl⟩
  | succ r ih =>
    obtain ⟨C,hc,he⟩ := ih (by omega)
    have hx : (levels n k \ C).Nonempty := by
      rw [sdiff_nonempty]
      intro hh
      have := card_le_card hh
      rw [levels_card] at this;omega
    obtain ⟨A,ha,hmin⟩ := exists_min_image _ toColex hx
    obtain ⟨hA,hA'⟩ := mem_sdiff.mp ha
    refine ⟨insert A C,⟨?_,?_⟩,by rw [card_insert_of_notMem hA',he]⟩
    · intro S hs
      rcases mem_insert.mp hs with rfl|h
      · exact (mem_powersetCard.mp hA).2
      exact hc.1 h
    intro S T hs ht
    apply mem_insert_of_mem
    rcases mem_insert.mp hs with rfl|h
    · by_contra hn
      exact ht.1.not_ge (hmin T (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ht.2⟩,hn⟩))
    exact hc.2 h ht

def band (n d : ℕ) := (univ : Face n).filter (fun i => i.val < d)
theorem band_card {d} (hd : d ≤ n) : (band n d).card = d := by
  conv_rhs => rw [← card_range d]
  apply card_bij (fun i _ => i.val)
  · simp [band]
  · exact fun _ _ _ _ h => Fin.ext h
  intro i hi
  rw [Finset.mem_range] at hi
  exact ⟨⟨i,by omega⟩,by simp [band,hi],rfl⟩

theorem band_init (n d k : ℕ) : IsInitSeg ((band n d).powersetCard k) k := by
  refine ⟨Set.sized_powersetCard ..,?_⟩
  intro S T hs ht
  refine mem_powersetCard.mpr ⟨?_,ht.2⟩
  intro i hi
  simp only [band,mem_filter,mem_univ,true_and]
  have h := Colex.forall_lt_mono
    ((toColex_image_lt_toColex_image Fin.val_strictMono).mpr ht.1).le (a := d)
  apply h _ _ (mem_image.mpr ⟨i,hi,rfl⟩)
  rintro _ h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp ((mem_powersetCard.mp hs).1 hx)).2

theorem seg_sub {A B : Finset (Face n)} {k} (ha : IsInitSeg A k) (hb : IsInitSeg B k)
    (h : A.card ≤ B.card) : A ⊆ B := by
  rcases ha.total hb with e|e
  · exact e
  exact (eq_of_subset_of_card_le e h).symm.subset

noncomputable def cascade : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, r => r
  | d+1, k, t, r =>
    if r = 0 then 0 else if t = 0 then 1 else
    if r ≤ d.choose k then cascade d k t r
    else d.choose t + cascade d (k-1) (t-1) (r-d.choose k)


theorem cascade_bound {d k t : ℕ} (hd : d ≤ n) (ht : t ≤ k)
    (A : Finset (Face n)) (ha : ∀ S ∈ A, S.card = k) (hr : A.card ≤ d.choose k) :
    cascade d k t A.card ≤ (∂^[k-t] A).card := by
  induction d generalizing k t A with
  | zero =>
    rw [cascade]
    by_cases e : k=0
    · rw [show k-t=0 by omega];exact le_rfl
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hr
    omega
  | succ d ih =>
    rw [cascade]
    split
    · exact Nat.zero_le _
    rename_i hne
    have hk : k ≤ d+1 := le_of_not_gt fun e => hne
      (Nat.eq_zero_of_le_zero (hr.trans_eq (Nat.choose_eq_zero_of_lt e)))
    split
    · rename_i h
      obtain ⟨S,hs⟩ := nonempty_iff_ne_empty.mpr (show A ≠ ∅ by simpa using hne)
      exact card_pos.mpr ⟨∅,mem_shadow_iterate_iff_exists_sdiff.mpr
        ⟨S,hs,empty_subset _,by simp [h,ha S hs]⟩⟩
    rename_i ht0
    split
    · exact ih (by omega) ht A ha ‹_›
    rename_i hb
    have hk' : 0 < k := by
      by_contra! h
      rw [show k=0 by omega,Nat.choose_zero_right] at hr hb;omega
    obtain ⟨C,hC,ec⟩ := segment (hr.trans (Nat.choose_le_choose k hd))
    refine le_trans ?_ (iterated_kk (k := k-t) (show (A : Set _).Sized k from fun _ h => ha _ h) ec.le hC)
    let V := band n d
    let z : Fin n := ⟨d,by omega⟩
    let P := V.powersetCard k
    have hp : P.card = d.choose k := by rw [card_powersetCard,band_card (by omega)]
    have sub : P ⊆ C := seg_sub (band_init ..) hC (by omega)
    have sub' : C ⊆ (band n (d+1)).powersetCard k :=
      seg_sub hC (band_init ..) (by rw [card_powersetCard,band_card hd,ec];exact hr)
    have hz : z ∉ V := by simp [z,V,band]
    have extra {S} (hs : S ∈ C \ P) : z ∈ S := by
      obtain ⟨hx,hy⟩ := mem_sdiff.mp hs
      by_contra hn
      apply hy
      refine mem_powersetCard.mpr ⟨?_,hC.1 hx⟩
      intro i hi
      have := (mem_filter.mp ((mem_powersetCard.mp (sub' hx)).1 hi)).2
      have h : i.val ≠ d := fun e => hn ((show i=z from Fin.ext e) ▸ hi)
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    let B := (C \ P).image (fun S => S.erase z)
    have he : B.card = A.card - d.choose k := by
      unfold B
      rw [card_image_of_injOn,card_sdiff_of_subset sub,hp,ec]
      intro S hS T hT e
      exact (insert_erase (extra hS)).symm.trans ((congrArg (insert z) e).trans (insert_erase (extra hT)))
    have he' : ∀ S ∈ B, S.card = k-1 ∧ z ∉ S := by
      intro S h
      obtain ⟨U,hu,rfl⟩ := mem_image.mp h
      exact ⟨by rw [card_erase_of_mem (extra hu),hC.1 (mem_sdiff.mp hu).1],by simp⟩
    have hc : B.card ≤ d.choose (k-1) := by
      rw [he]
      cases k with
      | zero => omega
      | succ k => rw [Nat.choose_succ_succ] at hr;simpa using Nat.sub_le_of_le_add hr
    let D := (∂^[k-t] B)
    have hh : cascade d (k-1) (t-1) (A.card-d.choose k) ≤ D.card := by
      rw [← he]
      have h := ih (by omega) (show t-1 ≤ k-1 by omega) B (fun S hs => (he' S hs).1) hc
      rwa [show k-1-(t-1) = k-t by omega] at h
    have hz' : ∀ T ∈ D, z ∉ T := by
      intro T h
      obtain ⟨S,hs,hu,_⟩ := mem_shadow_iterate_iff_exists_sdiff.mp h
      exact fun hx => (he' _ hs).2 (hu hx)
    have ht₁ : V.powersetCard t ⊆ ∂^[k-t] C := by
      intro T hT
      obtain ⟨hs,hc'⟩ := mem_powersetCard.mp hT
      have hs' : V ⊆ band n (d+1) := fun i h => mem_filter.mpr
        ⟨mem_univ _,Nat.lt_succ_of_lt (mem_filter.mp h).2⟩
      apply mem_shadow_iterate_iff_exists_sdiff.mpr
      by_cases e : k ≤ d
      · obtain ⟨S,h₁,h₂,h₃⟩ := exists_subsuperset_card_eq hs (hc'.le.trans ht)
          (show k ≤ V.card by rw [band_card (by omega)];exact e)
        exact ⟨S,sub (mem_powersetCard.mpr ⟨h₂,h₃⟩),h₁,by rw [card_sdiff_of_subset h₁,h₃,hc']⟩
      have hu : (band n (d+1)).powersetCard k ⊆ C :=
        seg_sub (band_init ..) hC (by rw [card_powersetCard,band_card hd,show k=d+1 by omega,Nat.choose_self];omega)
      exact ⟨_,hu (mem_powersetCard.mpr ⟨Subset.rfl,(band_card hd).trans (by omega)⟩),hs.trans hs',
        by rw [card_sdiff_of_subset (hs.trans hs'),band_card hd,hc',show k=d+1 by omega]⟩
    have ht₂ : D.image (insert z) ⊆ ∂^[k-t] C := by
      intro T hT
      obtain ⟨U,hu,rfl⟩ := mem_image.mp hT
      obtain ⟨S,hs,hh',eq⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hu
      obtain ⟨R,hR,rfl⟩ := mem_image.mp hs
      refine mem_shadow_iterate_iff_exists_sdiff.mpr
        ⟨R,(mem_sdiff.mp hR).1,insert_subset (extra hR) (hh'.trans (erase_subset ..)),?_⟩
      rw [show R \ insert z U = R.erase z \ U by ext; simp;tauto,eq]
    have hg := card_le_card (union_subset ht₁ ht₂)
    rw [card_union_of_disjoint,card_powersetCard,band_card (by omega),card_image_of_injOn] at hg
    · omega
    · intro S hs T ht' e
      have := congrArg (fun x : Face n => x.erase z) e
      simpa [hz' S hs,hz' T ht'] using this
    exact disjoint_left.mpr fun T h₁ h₂ => hz ((mem_powersetCard.mp h₁).1
      (by obtain ⟨U,_,rfl⟩ := mem_image.mp h₂;simp))

end PermAllN.Wave93B
