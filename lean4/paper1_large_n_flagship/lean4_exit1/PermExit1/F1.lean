module

public import PermExit1.BoardRank
public import PermExit1.OrdinarySquare
public import PermExit1.SixSlots
public import PermExit1.Controls76E

/-! Slot algebra, both actual quotients and the complete apolar ideal of the permanent. -/
@[expose] public section
noncomputable section
namespace PermExit1
open LinearMap Module
variable {K : Type*} [Field K] {n : ℕ}

/-- The full complementary dimension, before taking the intersection with the image. -/
theorem outer_rank (L : Parent K n) (j : ℕ) (hj : j ≤ n) :
    finrank K (Phi L (n-j) (Nat.sub_le n j)) + finrank K (outer L j hj) = n.choose j := by
  let V := Phi L (n-j) (Nat.sub_le n j)
  let f : Layer K (Fin n) j →ₗ[K] Dual K V := (top hj).compl₂ V.subtype
  obtain ⟨e, he⟩ := top_equiv K hj
  have hs : Function.Surjective f := by
    have he' : Function.Surjective (top (K := K) hj) := he ▸ e.surjective
    exact (dualMap_surjective_of_injective V.injective_subtype).comp he'
  have h := f.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hs, finrank_top, Subspace.dual_finrank_eq, layer_finrank] at h
  exact h

end PermExit1
