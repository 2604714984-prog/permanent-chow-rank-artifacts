module
public import PermExit1P1.ActualRows

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j : ℕ} {c : ℝ}

theorem noOccupiedRow (Q : LayerOp N D) (i k : Fin N) :
    swapMatrix Q (oneSite N i) i k = 0 := by
  rw [swapMatrix,Matrix.sum_apply]
  refine sum_eq_zero fun C _ => ?_
  rw [submatrix_apply,blockMatrix]
  split
  · rw [crossQ,of_apply]
    have h : ¬fits D (C.val ∪ (oneSite N i).val) (oneSite N i).val := by
      intro t
      have hi : i ∈ (oneSite N i).val := mem_singleton_self i
      exact disjoint_left.mp t.1 hi (mem_union_right _ hi)
    simp [rawQ,h]
  rfl

namespace SpectralData
variable (S : SpectralData N D j c)

theorem independentRow (i : Fin N) {e f : Signs N} (h : ∀ k, k ≠ i → e k = f k) :
    S.actualG i e = S.actualG i f := by
  have h0 (r) : S.actualMat r i i = 0 := by
    simp [actualMat,fixedMat,varyingMat,randomSum,Matrix.sum_apply,Matrix.smul_apply,swapOff]
  have he (k) : S.actualMat (fun t => (e t).2.2) i k = S.actualMat (fun t => (f t).2.2) i k := by
    simp only [actualMat,Matrix.add_apply,randomSum,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : t = i
    · simp [ht,varyingMat,Matrix.smul_apply,noOccupiedRow]
    rw [h t ht]
  unfold actualG mulVec dotProduct
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · simp [hk,h0]
  simp only [he,delVec,h k hk]

theorem sameRows {S' : SpectralData N D j c} (h : S.Q = S'.Q) :
    S.actualG = S'.actualG := by
  funext i e
  simp only [actualG,actualMat,randomSum,fixedMat,varyingMat,xCoef,tCoef,uCoef,plus,minus,total,h]

end SpectralData

end Perm86.P1
