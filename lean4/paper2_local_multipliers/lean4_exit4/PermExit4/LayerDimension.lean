module
public import PermExit4.BooleanComplex
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {J K : Type*} [Field K] [Fintype J] [DecidableEq J]
  {B C S : Finset J} {d k : ℕ}

def tier (K : Type*) [Field K] (B : Finset J) (k : ℕ) :=
  low J K (k+1) ⊓ LinearMap.ker (level B k - LinearMap.id)

theorem tier_iff {x : Words J K} :
    x ∈ tier K B k ↔ x ∈ low J K (k+1) ∧ level B k x = x := by
  simp [tier,sub_eq_zero]

theorem tier_support {x : Words J K} :
    x ∈ tier K B k ↔ ∀ S ∉ B.powersetCard k, x S = 0 := by
  rw [tier_iff]
  constructor
  · rintro ⟨hx,he⟩ S hs
    by_cases h : k+1 ≤ S.card
    · exact hx S h
    have hne : (B ∩ S).card ≠ k := by
      intro e
      have hh := card_le_card (inter_subset_right (s₁ := B) (s₂ := S))
      have eq : B ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hs (mem_powersetCard.mpr ⟨inter_eq_right.mp eq,by omega⟩)
    rw [← he, level_apply, ite_eq_right hne]
  · intro h
    constructor
    · exact fun S hs => h S fun he => (Nat.ne_of_gt hs) (mem_powersetCard.mp he).2
    · funext S
      rw [level_apply]
      split
      · rfl
      · rename_i e
        exact (h S fun hs => e (by rw [inter_eq_right.mpr (mem_powersetCard.mp hs).1,
          (mem_powersetCard.mp hs).2])).symm

theorem tier_rank (K : Type*) [Field K] (B : Finset J) (k : ℕ) :
    finrank K (tier K B k) = B.card.choose k := by
  let t := B.powersetCard k
  let f : tier K B k →ₗ[K] (t → K) :=
    { toFun := fun g i => g.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      apply Subtype.ext
      funext S
      by_cases hs : S ∈ t
      · exact congrFun he ⟨S,hs⟩
      rw [tier_support.mp a.property _ hs,tier_support.mp b.property _ hs]
    · intro g
      let x : Words J K := fun S => if h : S ∈ t then g ⟨S,h⟩ else 0
      have hx : x ∈ tier K B k := tier_support.mpr fun S hs => by unfold x; exact dite_eq_right hs
      exact ⟨⟨x,hx⟩, funext fun i => by simp [f,x,i.property]⟩
  rw [(LinearEquiv.ofBijective f hf).finrank_eq,finrank_pi,Fintype.card_coe,card_powersetCard]

def raiseTier (K : Type*) [Field K] (B : Finset J) (k : ℕ) :
    tier K B k →ₗ[K] tier K B (k+1) :=
  (up B).restrict fun x hx => by
    obtain ⟨hl,he⟩ := tier_iff.mp hx
    apply tier_iff.mpr
    exact ⟨by rw [up,LinearMap.sum_apply]; exact Submodule.sum_mem _ fun j _ => inc_low j hl,
      by rw [level_up,he]⟩

def lowerTier (K : Type*) [Field K] (B : Finset J) (k : ℕ) :
    tier K B (k+1) →ₗ[K] tier K B k :=
  (down B).restrict fun x hx => by
    obtain ⟨hl,he⟩ := tier_iff.mp hx
    exact tier_iff.mpr ⟨down_low _ hl, by rw [down_level,he]⟩

variable [CharZero K]

theorem upper_inj {x : Words J K} (h : B.card < 2*k)
    (hx : level B k x = x) {a : ℕ} (he : up B (down B x) + (a : K) • x = 0) :
    x = 0 := by
  suffices ∀ r l t : ℕ, ∀ y : Words J K, B.card < r+l → B.card < 2*l →
      level B l y = y → up B (down B y) + (t : K) • y = 0 → y = 0 from
    this (B.card+1) k a x (by omega) h hx he
  intro r
  induction r with
  | zero =>
    intro l _ y hr _ hy _
    rw [← hy]
    funext S
    have hl := card_le_card (inter_subset_left (s₁ := B) (s₂ := S))
    rw [level_apply,ite_eq_right (by omega : (B ∩ S).card ≠ l)]
    rfl
  | succ r ih =>
    intro l t y hr hl hy ht
    have e := ladder B l y
    rw [hy,eq_neg_of_add_eq_zero_left ht] at e
    let b := 2*l - B.card + t
    have e' : down B (up B y) = -((b : K) • y) := by
      rw [e,show (b : K) = 2*l - (B.card : K) + t by
        unfold b; rw [Nat.cast_add,Nat.cast_sub hl.le,Nat.cast_mul,Nat.cast_ofNat]]
      module
    have he' : up B y = 0 := ih (l+1) b _ (by omega) (by omega)
      (by rw [level_up,hy]) (by rw [e',map_neg,map_smul,neg_add_cancel])
    rw [he',map_zero,eq_neg_iff_add_eq_zero,zero_add] at e'
    exact (smul_eq_zero.mp e').resolve_left (Nat.cast_ne_zero.mpr (by unfold b; omega))

theorem onto_middle (K : Type*) [Field K] [CharZero K] (h : B.card = 2*k) :
    Function.Surjective (raiseTier K B k) := by
  let L := (raiseTier K B k).comp (lowerTier K B k)
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    apply Subtype.ext
    exact upper_inj (B := B) (k := k+1) (by omega) (tier_iff.mp x.property).2
      (a := 0) (by rw [Nat.cast_zero,zero_smul,add_zero]; exact congrArg Subtype.val hx)
  intro y
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hi y
  exact ⟨lowerTier K B k x,hx⟩

theorem central_dimension (K : Type*) [Field K] [CharZero K] (h : B.card = 2*k) :
    finrank K (central B (k : K) k) = (2*k).choose k - (2*k).choose (k+1) := by
  let f := raiseTier K B k
  let e : LinearMap.ker f ≃ₗ[K] central B (k : K) k :=
    { toFun := fun x => ⟨x.val.val,central_iff.mpr
        ⟨(tier_iff.mp x.val.property).1,(tier_iff.mp x.val.property).2,
          congrArg Subtype.val (show f x.val = 0 from x.property),by simp⟩⟩
      invFun := fun y => ⟨⟨y.val,tier_iff.mpr ⟨(central_iff.mp y.property).1,
        (central_iff.mp y.property).2.1⟩⟩,Subtype.ext (central_iff.mp y.property).2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto_middle K h),finrank_top,tier_rank,tier_rank,h] at he
  rw [← e.finrank_eq]
  omega

end PermExit4

