module

public import PermExit1P2.LexWords

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s : ℕ}

namespace Lex
open Initial
variable {Y : Space K n s} {R P S : Flags n} {r : History n} {i : Fin n}

theorem supportCap (a : Supported R P Y) :
    dim Y ≤ (Nat.choose (n-R.card) (s-P.card):ℝ) := by
  let D := univ.filter (fun S : Word n (s) => S.val ∩ R = P)
  have h : dim Y ≤ D.card := by
    apply supportDim
    intro y hy S hS
    by_contra e
    exact hS (mem_filter.mpr ⟨mem_univ _,a y hy S e⟩)
  have d : D.card ≤ (Rᶜ.powersetCard (s-P.card)).card := by
    apply card_le_card_of_injOn (fun S => S.val \ R)
    · intro S hS
      have g := card_sdiff_add_card_inter S.val R
      rw [(mem_filter.mp hS).2,S.property] at g
      exact mem_powersetCard.mpr ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2,
        by dsimp only;omega⟩
    · intro S hS T hT eq
      dsimp only at eq
      apply Subtype.ext
      have e : S.val ∩ R = T.val ∩ R :=
        (mem_filter.mp hS).2.trans (mem_filter.mp hT).2.symm
      ext i
      by_cases f : i ∈ R
      · simpa [f] using (show i ∈ S.val ∩ R ↔ i ∈ T.val ∩ R by rw [e])
      · simpa [f] using (show i ∈ S.val \ R ↔ i ∈ T.val \ R by rw [eq])
  rw [card_powersetCard,card_compl,Fintype.card_fin] at d
  exact h.trans (by exact_mod_cast d)

theorem base (a : Supported univ P Y) : Swap.volume (Swap.all n s) (mark [] Y) = dim Y := by
  have u : dim Y ≤ 1 := by
    have d := supportCap a
    rw [card_univ,Fintype.card_fin,Nat.sub_self] at d
    exact d.trans (by cases s-P.card <;> simp)
  by_cases z : Y=⊥
  · subst Y
    have g (S : Flags n) : mark [] (⊥ : Space K n s) S = 0 := by
      apply markZero
      rintro ⟨_,y,hy,e⟩
      rw [show y=0 from hy] at e
      exact e rfl
    simp [Swap.volume,g,dim]
  obtain ⟨y,hy,e⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  obtain ⟨w,hw⟩ : ∃ w, y w ≠ 0 := by
    by_contra! g
    exact e (funext g)
  have g : lead [] Y w.val := ⟨w.property,y,hy,hw⟩
  have l : 1 ≤ dim Y := by
    have b : K ∙ y ≤ Y := (span_singleton_le_iff_mem _ _).mpr hy
    simpa [dim,finrank_span_singleton e] using dim_mono b
  rw [Swap.volume,sum_eq_single_of_mem w.val (Swap.memAll.mpr w.property),markOne g]
  · exact le_antisymm l u
  intro S _ ne
  apply markZero
  intro b
  exact ne (by simpa using (leadSupport b a).trans (leadSupport g a).symm)

theorem mass (r : History n) (a : Supported R P Y) (h : R ∪ r.toFinset=univ) :
    Swap.volume (Swap.all n s) (mark r Y) = dim Y := by
  induction r generalizing Y R P with
  | nil =>
    have e : R=univ := by simpa using h
    exact base (e ▸ a : Supported univ P Y)
  | cons i r ih =>
    have e : insert i R ∪ r.toFinset = univ := by
      simpa [insert_union,union_insert] using h
    unfold Swap.volume
    simp only [markSplit,sum_add_distrib]
    exact (congrArg₂ (·+·) (ih (supportPiece a i true) e) (ih (supportPiece a i false) e)).trans
      (pieceSplit Y i)

theorem densityRate (r : History n) (h : r.toFinset=univ) (Y : Space K n s) :
    Swap.rate n s (mark r Y) = density Y := by
  rw [Swap.rate,mass r (R:=∅) (P:=∅) (by intro _ _ _ _;simp) (by simp [h])]
  rfl

theorem supportYes (a : Supported R P Y) (i : Fin n) (z : Bool) : Supported R P (piece Y i z) := by
  intro y hy W hw
  cases z
  · exact a y hy.1 W hw
  obtain ⟨v,hv,rfl⟩ := mem_map.mp (show y ∈ Y.map (wordProject K s i) from hy)
  exact a v hv W (fun e => hw (by simp [wordProject,e]))

