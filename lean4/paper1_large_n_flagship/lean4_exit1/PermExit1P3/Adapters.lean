module

public import PermExit1P3.Core
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
noncomputable section
namespace PermExit1P3

open Module Finset
open scoped Classical
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

def densityIn (X : Submodule K V) : ℝ := (finrank K X : ℝ)/finrank K V

theorem maximumInside (n : ℕ) (J : Submodule K V → Submodule K W) (Y : Submodule K V) :
    ∃ X ≤ Y, ∀ R ≤ Y, bonus n (densityIn R) (densityIn (J R)) ≤
      bonus n (densityIn X) (densityIn (J X)) := by
  let pair := fun X : Submodule K V => (finrank K X,finrank K (J X))
  let values := ((range (finrank K V+1)) ×ˢ (range (finrank K W+1))).filter
    (fun t => ∃ X ≤ Y, pair X=t)
  let score := fun t : ℕ × ℕ => bonus n ((t.1:ℝ)/finrank K V) ((t.2:ℝ)/finrank K W)
  have hit (X : Submodule K V) (h : X ≤ Y) : pair X ∈ values :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range_succ_iff.mpr X.finrank_le,
      mem_range_succ_iff.mpr (J X).finrank_le⟩,X,h,rfl⟩
  obtain ⟨t,ht,best⟩ := values.exists_max_image score ⟨_,hit Y le_rfl⟩
  obtain ⟨X,hX,rfl⟩ := (mem_filter.mp ht).2
  exact ⟨X,hX,fun R hR => best _ (hit R hR)⟩

omit [Module.Finite K V] in
theorem halfInside (J : Submodule K V → Submodule K W) (mono : Monotone J)
    (Y : Submodule K V) (h : 3/4 < densityIn Y) (size : 2 ≤ finrank K V) :
    ∃ X ≤ Y, 1/3 ≤ densityIn X ∧ densityIn X ≤ 3/4 ∧ densityIn (J X) ≤ densityIn (J Y) := by
  have p : (0:ℝ) < finrank K V := by exact_mod_cast (by omega : 0 < finrank K V)
  have a := (lt_div_iff₀ p).mp h
  let k := finrank K V / 2
  have u : 2*k ≤ finrank K V := by unfold k; omega
  have l : finrank K V ≤ 3*k := by unfold k; omega
  have b : (2:ℝ)*k ≤ finrank K V := by exact_mod_cast u
  have c : (finrank K V:ℝ) ≤ 3*k := by exact_mod_cast l
  have d : k ≤ finrank K Y := by exact_mod_cast (by linarith : (k:ℝ) ≤ finrank K Y)
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank d
  let X := Submodule.span K (Set.range (Y.subtype ∘ f))
  have x : X ≤ Y := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (f i).property)
  have e : finrank K X = k := by
    have hi := hf.map' Y.subtype (LinearMap.ker_eq_bot.mpr Y.subtype_injective)
    simpa only [Fintype.card_fin] using finrank_span_eq_card hi
  refine ⟨X,x,?_,?_,?_⟩
  · rw [densityIn,e,le_div_iff₀ p]; linarith
  · rw [densityIn,e,div_le_iff₀ p]; linarith
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Submodule.finrank_mono (mono x)))
      (Nat.cast_nonneg _)

end PermExit1P3
