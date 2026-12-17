module
public import PermAllN.Wave93B.Fractions
public import PermAllN.Wave93B.BoxLeading

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Clifford
set_option maxHeartbeats 1600000

variable {K Ω : Type*} [Field K] [Fintype Ω]
def labelK (a : Ω) := (Fintype.equivFin Ω a).val
theorem labelK_inj : Function.Injective (labelK (Ω:=Ω)) :=
  fun _ _ h => (Fintype.equivFin Ω).injective (Fin.ext h)

def FlagK (x : (Ω → K)) (S : Ω) :=
  x S ≠ 0 ∧ ∀ T, x T ≠ 0 → labelK T ≤ labelK S

def flagsK (U : Submodule K ((Ω → K))) : Finset (Ω) := by
  classical
  exact univ.filter fun S => ∃ x ∈ U, FlagK x S

theorem mem_flagsK (U : Submodule K ((Ω → K))) (S : Ω) :
    S ∈ flagsK U ↔ ∃ x ∈ U, FlagK x S := by
  classical
  simp [flagsK]

theorem flagsK_card (U : Submodule K ((Ω → K))) : (flagsK U).card = finrank K U := by
  classical
  apply le_antisymm
  · choose u hu hn using fun i : flagsK U => (mem_flagsK U i).mp i.property
    have he := Six.triangular (fun i : flagsK U => (⟨u i,hu i⟩ : U))
      (LinearMap.id : U →ₗ[K] U)
      (fun i => (LinearMap.proj i.val).domRestrict U) (fun i => -(labelK i.val : ℤ))
      (fun x hx i => by rw [show x = 0 from hx,map_zero]) (fun i => (hn i).1)
      (fun i j h => by
        rcases ((hn j).2 i.val h).eq_or_lt with he|he
        · exact .inl (Subtype.ext (labelK_inj he))
        · exact .inr (by omega))
    rw [Fintype.card_coe] at he
    exact he.trans (finrank_range_le _)
  · let f := (LinearMap.pi (fun i : flagsK U =>
      LinearMap.proj i.val : ↥(flagsK U) → (Ω → K) →ₗ[K] K)).domRestrict U
    have hi : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).mpr
      intro x hx
      by_contra hn
      obtain ⟨a,ha⟩ := Function.ne_iff.mp (show x.val ≠ 0 from fun e => hn (Subtype.ext e))
      obtain ⟨t,ht,hmax⟩ := exists_max_image (univ.filter (fun i => x.val i ≠ 0)) labelK
        ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
      have hm := (mem_filter.mp ht).2
      exact hm (congrFun hx ⟨t,(mem_flagsK U t).mpr ⟨x,x.property,hm,
        fun i h => hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)⟩⟩)
    have hh := finrank_le_finrank_of_injective hi
    rwa [finrank_pi,Fintype.card_coe] at hh



omit [Fintype Ω] in
theorem sum_mask {j} (B : Finset Ω) (mask : Ω → Face n)
    (h : ∀ a ∈ B, (mask a).card=j) :
    (∑ i : Fin n, (B.filter (fun a => i ∈ mask a)).card) = j*B.card := by
  simp only [Finset.card_filter]
  rw [sum_comm,mul_comm,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro a ha
  rw [← Finset.card_filter]
  simp [h a ha]

theorem mask_ratio {X : EndSpace K (Ω → K)} {U : Submodule K (Ω → K)} {j}
    (mask : Ω → Face n)
    (hs : ∀ x ∈ U, ∀ a, x a ≠ 0 → (mask a).card=j)
    (hm : ∀ i : Fin n, ∃ f ∈ X, ∀ x, f x = 0 → ∀ a, x a ≠ 0 → i ∈ mask a) :
    Proportion X U n j := by
  intro f hf
  have e : (∑ i : Fin n, ((flagsK U).filter fun a => i ∈ mask a).card) = j*finrank K U := by
    rw [sum_mask,flagsK_card]
    intro a ha
    obtain ⟨x,hx,he⟩ := (mem_flagsK _ _).mp ha
    exact hs _ hx _ he.1
  have hh : n * finrank K (held U f) ≤ j*finrank K U := by
    rw [← e,show n * finrank K (held U f) = ∑ _ : Fin n, finrank K (held U f) by simp]
    apply sum_le_sum
    intro i _
    obtain ⟨g,hg,ht⟩ := hm i
    have ha : sz (held U f) ≤ sz (held U g) := by
      linarith only [hf _ hg,null U f,null U g]
    unfold sz at ha
    apply le_trans (show finrank K (held U f) ≤ finrank K (held U g) by exact_mod_cast ha)
    rw [← flagsK_card]
    apply card_le_card
    intro a h
    obtain ⟨x,hx,hx'⟩ := (mem_flagsK _ _).mp h
    exact mem_filter.mpr ⟨(mem_flagsK _ _).mpr ⟨x,hx.1,hx'⟩,ht x (mem_ker.mp hx.2) a hx'.1⟩
  unfold sz
  exact_mod_cast hh

end Clifford

end PermAllN.Wave93B
