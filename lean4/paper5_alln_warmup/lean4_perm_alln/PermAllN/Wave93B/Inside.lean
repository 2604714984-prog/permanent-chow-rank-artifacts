module
public import PermAllN.Wave93B.Quad
public import PermAllN.Wave93B.WeakPair

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

variable {A Y O : Submodule K (V K n)}

def PairingIn (A Y O : Submodule K (V K n)) :=
  ∀ x ∈ A, ∀ y ∈ Y, x ⋄ y ∈ O

theorem paired_piv (h : PairingIn A Y O) : Covers (piv A) (piv Y) (piv O) := by
  intro S hS T hT hd
  obtain ⟨x,hx,hx'⟩ := (mem_piv _ _).mp hS
  obtain ⟨y,hy,hy'⟩ := (mem_piv _ _).mp hT
  exact (mem_piv _ _).mpr ⟨_,h _ hx _ hy,lead_product hx' hy' hd⟩

theorem paired_mix (h : PairingIn A Y O) : PairingIn (A ⊔ Y) (A ⊓ Y) O := by
  intro x hx y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add sqMul,LinearMap.add_apply,sqMul_comm v]
  exact O.add_mem (h _ hu _ hy.2) (h _ hy.1 _ hv)

theorem piv_mono (h : A ≤ Y) : piv A ⊆ piv Y := by
  intro S hs
  obtain ⟨x,hx,he⟩ := (mem_piv _ _).mp hs
  exact (mem_piv _ _).mpr ⟨x,h hx,he⟩

theorem pair_extra (ht : t ∉ B) (hi : i ∈ B) (hh : piv Y = good t B 2)
    (hc : PairingIn A Y O) (he : ({t,i} : Face n) ∈ piv (A ⊔ Y)) :
    (B.card-1).choose 2 ≤ (piv O \ good t B 4).card +
      ((piv Y).card - (piv (A ⊓ Y)).card) := by
  let G := (B.erase i).powersetCard 2
  have hG (S) (h : S ∈ G) : S ⊆ B.erase i ∧ S.card=2 := mem_powersetCard.mp h
  have hd (S) (h : S ∈ G) : Disjoint ({t,i} : Face n) S := by
    apply disjoint_left.mpr
    intro x hx h'
    have e := (hG _ h).1 h'
    simp at e hx;grind
  have hs : G ⊆ piv Y := by
    intro S h
    obtain ⟨ha,hb⟩ := hG _ h
    rw [hh]
    exact off_edge ht (fun h => ht (mem_erase.mp (ha h)).2) hb
  let Z := piv (A ⊓ Y)
  have hz : (G ∩ Z).card ≤ (piv O \ good t B 4).card := by
    apply card_le_card_of_injOn (fun S => ({t,i} : Face n) ∪ S)
    · intro S h
      obtain ⟨hS,hz⟩ := mem_inter.mp h
      refine mem_sdiff.mpr ⟨paired_piv (paired_mix hc) _ he _ hz (hd _ hS),?_⟩
      intro e
      apply (mem_sdiff.mp e).2
      obtain ⟨ha,hb⟩ := hG _ hS
      have hn : i ∉ S := fun h => (mem_erase.mp (ha h)).1 rfl
      exact mem_image.mpr ⟨insert i S,mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hi,ha.trans (erase_subset ..)⟩,
          by rw [card_insert_of_notMem hn,hb]⟩,by simp⟩
    intro S hS T hT e
    have := congrArg (fun W => W \ ({t,i} : Face n)) e
    simpa only [union_sdiff_cancel_left (hd S (mem_inter.mp hS).1),
      union_sdiff_cancel_left (hd T (mem_inter.mp hT).1)] using this
  have hu : (G \ Z).card ≤ (piv Y).card - Z.card := by
    rw [← card_sdiff_of_subset (show Z ⊆ piv Y from piv_mono inf_le_right)]
    exact card_le_card (sdiff_subset_sdiff hs (Subset.refl _))
  have hg : G.card=(B.card-1).choose 2 := by rw [show G = (B.erase i).powersetCard 2 by rfl,
    card_powersetCard,card_erase_of_mem hi]
  change _ ≤ _ + ((piv Y).card-Z.card)
  rw [← hg,← card_sdiff_add_card_inter G Z,add_comm]
  exact Nat.add_le_add hz hu

theorem force_inside (ht : t ∉ B) (hh : piv Y = good t B 2)
    (hc : PairingIn A Y O) (hl : ∀ S ∈ piv (A ⊔ Y), S.card=2)
    (hg : (piv O \ good t B 4).card + n.choose 2 < (B.card-1).choose 2 + finrank K A) :
    A ≤ Y := by
  have hsub : piv (A ⊔ Y) ⊆ levels n 2 := fun _ h => mem_powersetCard.mpr ⟨subset_univ _,hl _ h⟩
  have hu := card_le_card hsub
  rw [levels_card,piv_card] at hu
  have h : piv (A ⊔ Y) ⊆ piv Y := by
    intro S hs
    by_contra he
    have hgap : S ∈ gap t B 2 := Classical.byContradiction fun h =>
      he (hh.symm ▸ mem_sdiff.mpr ⟨hsub hs,h⟩)
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hgap
    obtain ⟨ht',ht''⟩ := mem_powersetCard.mp hT
    obtain ⟨i,rfl⟩ := card_eq_one.mp ht''
    have e := pair_extra ht (ht' (mem_singleton_self _)) hh hc hs
    rw [piv_card,piv_card] at e
    change (B.card-1).choose 2 ≤ (piv O \ good t B 4).card + (finrank K Y - finrank K ↥(A ⊓ Y)) at e
    change finrank K ↥(A ⊔ Y) ≤ n.choose 2 at hu
    have hm : finrank K ↥(A ⊓ Y) ≤ finrank K Y := Submodule.finrank_mono inf_le_right
    have hv : finrank K ↥(A ⊔ Y) + finrank K ↥(A ⊓ Y) = finrank K A + finrank K Y :=
      Submodule.finrank_sup_add_finrank_inf_eq A Y
    omega
  have e := card_le_card h
  rw [piv_card,piv_card] at e
  exact sup_eq_right.mp (Submodule.eq_of_le_of_finrank_le le_sup_right e).symm

end Star

end PermAllN.Wave93B

