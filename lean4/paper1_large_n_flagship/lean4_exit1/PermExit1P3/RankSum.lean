module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PermExit1P3

open Module Finset
open LinearMap (range ker)
variable {K V W Z : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

theorem imageRank [FiniteDimensional K V] (S : Submodule K V) (f : V →ₗ[K] W) :
    finrank K (S.map f) + finrank K (S ⊓ ker f : Submodule K V) = finrank K S := by
  have e : (ker (f.comp S.subtype)).map S.subtype = S ⊓ ker f := by
    ext x
    constructor
    · rintro ⟨y,h,rfl⟩
      exact ⟨y.property,h⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨x,a⟩,b,rfl⟩
  have h := (f.comp S.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype] at h
  rw [← e,Submodule.finrank_map_subtype_eq]; exact h

theorem jointRank [FiniteDimensional K V] (f : V →ₗ[K] W) (g : V →ₗ[K] Z) :
    finrank K (range f)+finrank K ((ker f).map g) =
    finrank K (range g)+finrank K ((ker g).map f) := by
  have a := imageRank (ker f) g
  have b := imageRank (ker g) f
  rw [inf_comm] at b
  have := f.finrank_range_add_finrank_ker
  have := g.finrank_range_add_finrank_ker
  omega

theorem rankStep [FiniteDimensional K W] (f : V →ₗ[K] W) (S : Submodule K W) :
    finrank K (range (S.mkQ.comp f))+finrank K S = finrank K (range f ⊔ S : Submodule K W) := by
  rw [LinearMap.range_comp]
  have a := imageRank (range f) S.mkQ
  rw [Submodule.ker_mkQ] at a
  have b := Submodule.finrank_sup_add_finrank_inf_eq (range f) S
  omega

variable {U : ℕ → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module K (U j)]
  (A : ∀ j, U j →ₗ[K] V)

def layersBefore (s : Finset ℕ) (j : ℕ) :=
  ⨆ i ∈ s, ⨆ (_ : i < j), range (A i)

theorem stackedRank [FiniteDimensional K V] (s : Finset ℕ) :
    (∑ j ∈ s, finrank K (range ((layersBefore A s j).mkQ.comp (A j)))) =
    finrank K ((⨆ j ∈ s, range (A j)) : Submodule K V) := by
  induction s using Finset.induction_on_max with
  | empty =>
    have e : (⨆ j ∈ (∅ : Finset ℕ), range (A j)) = (⊥ : Submodule K V) :=
      eq_bot_iff.mpr (iSup_le (fun j => iSup_le (fun hj => False.elim (notMem_empty j hj))))
    rw [e,sum_empty,finrank_bot]
  | insert i s h ih =>
    have ni : i ∉ s := fun hi => (lt_irrefl i) (h i hi)
    have e : layersBefore A (insert i s) i = ⨆ j ∈ s, range (A j) := by
      unfold layersBefore
      rw [Finset.iSup_insert]
      simp only [lt_self_iff_false, iSup_false,bot_sup_eq]
      exact iSup_congr fun j => iSup_congr fun hj => by simp [h j hj]
    rw [sum_insert ni,Finset.iSup_insert,e]
    have d : (∑ j ∈ s, finrank K (range ((layersBefore A (insert i s) j).mkQ.comp (A j)))) =
        finrank K ((⨆ j ∈ s, range (A j)) : Submodule K V) := by
      apply Eq.trans _ ih
      refine sum_congr rfl ?_
      intro j hj
      have t : layersBefore A (insert i s) j = layersBefore A s j := by
        unfold layersBefore
        rw [Finset.iSup_insert]
        simp [not_lt.mpr (h j hj).le]
      rw [t]
    rw [d,rankStep]

end PermExit1P3
