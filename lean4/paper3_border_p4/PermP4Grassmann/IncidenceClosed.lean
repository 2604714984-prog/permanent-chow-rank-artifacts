module

public import PermP4Grassmann.Family
public import PermP4Grassmann.FamilyRank
public import PermP4Grassmann.ChartTransfer
public import PermP4Grassmann.Descent

/-! Closedness of the incidence condition on arbitrary matrices.
The common field point carries both witnesses and the rank relation.
Over a nonclosed field the assertion is geometric, allowing an extension. -/
@[expose] public section
noncomputable section
namespace PermP4Grassmann
open Matrix Module IsLocalRing

universe u
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]
variable {K : Type u} [Field K] {d e r : ℕ}

namespace Family
variable {S E : Type*} [Field E]

omit [Fintype ι] [DecidableEq ι] [Fintype α] in
theorem specialize_slot (w : (S → K) →+* E) (A : S → Matrix ι ι K) :
    specialize w (fun s => slot α (A s)) = slot α (specialize w A) := by
  ext x y
  by_cases h : x.2 = y.2
  · simp [specialize, slot, h]
  · simp only [specialize,slot,of_apply,h,ite_false]
    exact map_zero w

theorem specialize_nullity (w : (S → K) →+* E) (A : S → Matrix ι ι K)
    (h : ∀ s, finrank K (A s).mulVecLin.ker = d) :
    finrank E (specialize w A).mulVecLin.ker = d := by
  obtain ⟨s⟩ : Nonempty S := by
    by_contra! he
    have : w 0 = w 1 := congrArg w (funext (fun i => isEmptyElim i))
    simp at this
  have he (t) : (A t).rank = (A s).rank := by
    have ht := (A t).mulVecLin.finrank_range_add_finrank_ker
    have hs := (A s).mulVecLin.finrank_range_add_finrank_ker
    rw [h] at ht hs
    exact Nat.add_right_cancel (ht.trans hs.symm)
  exact (Descent.nullity_eq (family_rank_eq w A he)).trans (h s)

theorem specialize_incident (w : (S → K) →+* E) (M : S → Matrix (ι × α) (κ × β) K)
    (h : ∀ s, M s ∈ incidence K d e r) :
    specialize w M ∈ incidence E d e r := by
  choose A B ha hb hr using h
  refine ⟨specialize w A, specialize w B, specialize_nullity w A ha,
    specialize_nullity w B hb, ?_⟩
  have hh : (specialize w (fun s => cut (A s) (B s) (M s))).rank ≤ r :=
    family_rank_le w _ hr
  have hb' : specialize w (fun s => (slot β (B s))ᵀ) =
      (slot β (specialize w B))ᵀ := by
    rw [← specialize_slot]
    rfl
  simp only [cut, specialize_mul, specialize_slot, hb'] at hh
  exact hh

end Family

theorem incidence_geometric {X : Matrix (ι × α) (κ × β) K}
    (h : X ∈ zcl K (incidence K d e r)) :
    ∃ (E : Type u) (_ : Field E) (φ : K →+* E), X.map φ ∈ incidence E d e r := by
  obtain ⟨E,hE,O,φ,w,P,hP,hX⟩ := family_lift h
  refine ⟨ResidueField O, inferInstance, φ, ?_⟩
  rw [← hX]
  apply specialize_incidence O
  rw [hP]
  exact Family.specialize_incident w Subtype.val (fun s => s.property)

theorem incidence_closed [IsAlgClosed K] :
    zcl K (incidence K d e r : Set (Matrix (ι × α) (κ × β) K)) = incidence K d e r := by
  refine Set.Subset.antisymm ?_ (subset_closed _)
  intro X hX
  obtain ⟨E,hE,φ,hφ⟩ := incidence_geometric hX
  exact incidence_descent φ hφ

end PermP4Grassmann
