module
public import PermPaper4Barriers.SmithJump

open Finset Module
open scoped Classical
noncomputable section
namespace PermPaper4Barriers.Smith
@[expose] public section

variable {ι α R K : Type} [Fintype ι] [Fintype α] [CommRing R] [CommRing K]

/-- A family of coordinate sums, each with its own distinguished unit coordinate. -/
structure Blocks (ι α : Type) where
  supp : α → Set ι
  pivot : α → ι
  isolated : ∀ i j, pivot i ∈ supp j ↔ i = j

namespace Blocks

variable (A : Blocks ι α)

abbrev Tail := {i : ι // i ∉ Set.range A.pivot}

def indicator (R : Type) [CommRing R] (j : α) (i : ι) : R := if i ∈ A.supp j then 1 else 0

def space (R : Type) [CommRing R] := Submodule.span R (Set.range (A.indicator R))

/-- The projection subtracts the coefficient at each distinguished word and then
forgets the distinguished coordinates. -/
def projection (R : Type) [CommRing R] : Matrix A.Tail ι R :=
  Matrix.of fun i t => (if i.val = t then 1 else 0) -
    ∑ j : α, A.indicator R j i.val * (if A.pivot j = t then 1 else 0)

omit [Fintype ι] in
theorem base_change (φ : R →+* K) : (A.projection R).map φ = A.projection K := by
  ext i t
  simp [projection,indicator,apply_ite]

theorem projection_apply (x : ι → R) (i : A.Tail) :
    (A.projection R).mulVecLin x i =
      x i.val - ∑ j : α, x (A.pivot j) * A.indicator R j i.val := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec,dotProduct,projection,Matrix.of_apply,
    sub_mul,sum_sub_distrib,ite_mul,zero_mul,one_mul,sum_ite_eq,mem_univ,ite_true,sum_mul]
  rw [sum_comm]
  simp [mul_comm]

theorem kernel (R : Type) [CommRing R] :
    LinearMap.ker (A.projection R).mulVecLin = A.space R := by
  apply le_antisymm
  · intro x hx
    have he : x = ∑ j, x (A.pivot j) • A.indicator R j := by
      funext i
      rw [Finset.sum_apply]
      by_cases hi : i ∈ Set.range A.pivot
      · obtain ⟨j,rfl⟩ := hi
        simp [indicator,A.isolated]
      have h := congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩
      rw [projection_apply] at h
      exact sub_eq_zero.mp h
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext i
  rw [projection_apply,sum_eq_single_of_mem j (mem_univ _)]
  · simp [indicator,A.isolated]
  intro l _ hl
  rw [show A.indicator R j (A.pivot l) = 0 by simp [indicator,A.isolated,hl],zero_mul]

theorem onto (R : Type) [CommRing R] : Function.Surjective (A.projection R).mulVecLin := by
  intro y
  let x : ι → R := fun i => if h : i ∈ Set.range A.pivot then 0 else y ⟨i,h⟩
  refine ⟨x,?_⟩
  funext i
  have hx (j : α) : x (A.pivot j) = 0 := dite_eq_left (Set.mem_range_self _)
  rw [projection_apply]
  simp only [hx,zero_mul,sum_const_zero,sub_zero]
  exact dite_eq_right i.property

def quotientEquiv (R : Type) [CommRing R] : ((ι → R) ⧸ A.space R) ≃ₗ[R] (A.Tail → R) :=
  (Submodule.quotEquivOfEq _ _ (A.kernel R).symm).trans
    ((A.projection R).mulVecLin.quotKerEquivOfSurjective (A.onto R))

end Blocks

end
end PermPaper4Barriers.Smith
