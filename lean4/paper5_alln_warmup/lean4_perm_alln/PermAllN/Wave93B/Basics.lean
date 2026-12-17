module
public import PermAllN.Wave93B.StarSets

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

abbrev V (K : Type*) (n : ℕ) := Sq K (Fin n)
def Homog (a : ℕ) (u : V K n) := ∀ S, u S ≠ 0 → S.card=a
def Supported (t : Fin n) (B : Face n) (a : ℕ) (u : V K n) :=
  ∀ S, u S ≠ 0 → S ∈ gap t B a
def remainder (U : Submodule K (V K n)) (t : Fin n) (B : Face n) (a : ℕ) : Submodule K (V K n) where
  carrier := {x | x ∈ U ∧ ∀ S ∈ good t B a, x S = 0}
  zero_mem' := ⟨U.zero_mem,fun _ _ => rfl⟩
  add_mem' := fun h k => ⟨U.add_mem h.1 k.1,fun S hs => by simp [h.2 S hs,k.2 S hs]⟩
  smul_mem' := fun c _ h => ⟨U.smul_mem c h.1,fun S hs => by simp [h.2 S hs]⟩

theorem reserve {a : ℕ} {U : Submodule K (V K n)}
    (hg : good t B a ⊆ piv U) :
    (good t B a).card + finrank K (remainder U t B a) ≤ finrank K U := by
  have hd : Disjoint (good t B a) (piv (remainder U t B a)) := by
    apply disjoint_left.mpr
    intro S hs hu
    obtain ⟨x,hx,hn⟩ := (mem_piv _ _).mp hu
    exact hn.1 (hx.2 S hs)
  have hs : good t B a ∪ piv (remainder U t B a) ⊆ piv U := by
    apply union_subset hg
    intro S hs
    obtain ⟨x,hx,hn⟩ := (mem_piv _ _).mp hs
    exact (mem_piv _ _).mpr ⟨x,hx.1,hn⟩
  have e := card_le_card hs
  rwa [card_union_of_disjoint hd,piv_card,piv_card] at e

theorem remainder_mem {a : ℕ} {U : Submodule K (V K n)} {x : V K n}
    (hu : x ∈ U) (hs : Supported t B a x) : x ∈ remainder U t B a := by
  refine ⟨hu,fun S h => ?_⟩
  exact show x S=0 from by_contra fun he => (mem_sdiff.mp h).2 (hs S he)

theorem projected {U : Submodule K (V K n)} (x : V K n) :
    ∃ y ∈ U, ∀ S ∈ piv U, y S=x S := by
  classical
  let f := (LinearMap.pi (fun i : piv U =>
      LinearMap.proj i.val : ↥(piv U) → V K n →ₗ[K] K)).domRestrict U
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro u hu
    by_contra hn
    obtain ⟨a,ha⟩ := Function.ne_iff.mp (show u.val ≠ 0 from fun e => hn (Subtype.ext e))
    obtain ⟨z,hz,hmax⟩ := exists_max_image (univ.filter (fun i => u.val i ≠ 0)) wt
      ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    have hm := (mem_filter.mp hz).2
    exact hm (congrFun hu ⟨z,(mem_piv _ _).mpr ⟨u,u.property,hm,
      fun i h => hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)⟩⟩)
  have he : finrank K U = finrank K (↥(piv U) → K) := by rw [finrank_pi,Fintype.card_coe,piv_card]
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
    (fun i => x i.val)
  exact ⟨_,u.property,fun S h => congrFun hu ⟨S,h⟩⟩

theorem split_off {a : ℕ} {U : Submodule K (V K n)}
    (hg : good t B a ⊆ piv U) (hu : ∀ y ∈ U, Homog a y)
    {x : V K n} (hx : Homog a x) :
    ∃ e : V K n, Supported t B a e ∧ x-e ∈ U := by
  obtain ⟨z,hz,he⟩ := projected (U:=U) x
  refine ⟨x-z,?_,by simpa⟩
  intro S hs
  have ha : S.card=a := by
    by_cases h : x S = 0
    · exact hu z hz _ (by intro e;simp [h,e] at hs)
    exact hx _ h
  by_contra h
  have hh := he S (hg (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ha⟩,h⟩))
  simp [hh] at hs

end Star

end PermAllN.Wave93B

