module
public import PermAllN.Wave93B.TensorBound

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

variable {K : Type*} [Field K]
def heightB (B : Box n) := wt B.1 + 2^n * wt B.2

theorem heightB_inj : Function.Injective (heightB (n := n)) := by
  intro S T he
  unfold heightB at he
  have hm := congrArg (· % 2^n) he
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (wt_bound S.1 n fun i _ => i.isLt),
    Nat.mod_eq_of_lt (wt_bound T.1 n fun i _ => i.isLt)] at hm
  rw [hm] at he
  exact Prod.ext (wt_inj hm) (wt_inj (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel he)))

def BoxLead (x : (Box n → K)) (S : Box n) :=
  x S ≠ 0 ∧ ∀ T, x T ≠ 0 → heightB T ≤ heightB S

def cornersB (U : Submodule K ((Box n → K))) : Finset (Box n) := by
  classical
  exact univ.filter fun S => ∃ x ∈ U, BoxLead x S

theorem mem_cornersB (U : Submodule K ((Box n → K))) (S : Box n) :
    S ∈ cornersB U ↔ ∃ x ∈ U, BoxLead x S := by
  classical
  simp [cornersB]

theorem cornersB_card (U : Submodule K ((Box n → K))) : (cornersB U).card = finrank K U := by
  classical
  apply le_antisymm
  · choose u hu hn using fun i : cornersB U => (mem_cornersB U i).mp i.property
    have he := Six.triangular (fun i : cornersB U => (⟨u i,hu i⟩ : U))
      (LinearMap.id : U →ₗ[K] U)
      (fun i => (LinearMap.proj i.val).domRestrict U) (fun i => -(heightB i.val : ℤ))
      (fun x hx i => by rw [show x = 0 from hx,map_zero]) (fun i => (hn i).1)
      (fun i j h => by
        rcases ((hn j).2 i.val h).eq_or_lt with he|he
        · exact .inl (Subtype.ext (heightB_inj he))
        · exact .inr (by omega))
    rw [Fintype.card_coe] at he
    exact he.trans (finrank_range_le _)
  · let f := (LinearMap.pi (fun i : cornersB U =>
      LinearMap.proj i.val : ↥(cornersB U) → (Box n → K) →ₗ[K] K)).domRestrict U
    have hi : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).mpr
      intro x hx
      by_contra hn
      obtain ⟨a,ha⟩ := Function.ne_iff.mp (show x.val ≠ 0 from fun e => hn (Subtype.ext e))
      obtain ⟨t,ht,hmax⟩ := exists_max_image (univ.filter (fun i => x.val i ≠ 0)) heightB
        ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
      have hm := (mem_filter.mp ht).2
      exact hm (congrFun hx ⟨t,(mem_cornersB U t).mpr ⟨x,x.property,hm,
        fun i h => hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)⟩⟩)
    have hh := finrank_le_finrank_of_injective hi
    rwa [finrank_pi,Fintype.card_coe] at hh


end PermAllN.Wave93B

