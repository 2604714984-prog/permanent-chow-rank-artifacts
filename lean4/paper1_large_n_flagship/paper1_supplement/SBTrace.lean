import PermExit1P1.TraceBounds

/-! Proposition 1 for real moments, the second full-space bound of
Lemma 21 and the independence of all three local signs in Lemma 26. -/

noncomputable section
namespace Paper1
open Perm86.P1 Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {n N D j : ℕ} {c l w m : ℝ}

theorem trace_product_real (S : SpectralData N D j c) (hw : 0 < w) (hm : 0 < m)
    (hn : windowStart D w m ≤ n) (hN : (n:ℝ)/2 ≤ N) (hN' : N ≤ 2*n)
    (hj : |(j:ℝ)-N/2| ≤ w*(n:ℝ)^(3/4:ℝ)) (hl : 4 < l)
    (hlog : log n ≤ l) (hu : l ≤ m*√n*log n)
    (W : Space N D) (V : Space N j) (him : S.Q.mulVecLin.range ≤ W) :
    let C := combinedCost D c (uniformPrice D c)
    let E := relativeError N j l C
    let v := densityOf V
    let τ := meanMix (ortho V)
    0 < C ∧ ‖normalized (ortho V * S.residual)‖ ≤ E v τ ∧
    v - E v τ ≤ densityOf (productSpace W V) ∧
    meanMix (1-ortho V) = τ ∧
    v - E (1-v) τ - C*(l/N)^2 ≤ densityOf (productSpace W V) := by
  have hs : boundaryIndex D w ≤ n := (max_le_iff.mp hn).1
  obtain ⟨h0,lo,hi⟩ := centralBand hw hs hN hj
  have hb := S.uniformAnalyticCost h0 lo hi hN' hl hlog (windowOrder hm hn hN hu)
  have h := windowTransfer S hw hs hN hN' hj hl hlog S.actualG S.flipG hb W V him
  exact ⟨h.1, h.2.1, h.2.2.2⟩

theorem both_normalizations (S : SpectralData N D j c)
    (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (x : Board N → ℂ) :
    energy (S.T *ᵥ x) ≤ (normCost D c)^2 * energy x ∧
    energy (S.U *ᵥ x) ≤ (normCost D c)^2 * energy x := by
  refine ⟨S.Tenergy lo hi x, ?_⟩
  rw [S.expandU, sum_comm]
  refine scaleSandwich S.Qᵀ (fun b => (raiseSet b.val)ᴴ) (fun a => raiseSet a.val)
    S.coefficient.2.2.2 (fun _ => deleteEnergy _) x S.positiveConstants.2.2
    (S.ratioBand lo hi).2 (energyNonneg x) ?_
  simpa only [sum_const,card_univ,sliceCard,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun a _ => raiseEnergy (a : Slice N D).val x

private theorem blocked (Q : LayerOp N D) (i k : Fin N) :
    swapMatrix Q (oneSite N i) i k = 0 := by
  rw [swapMatrix,Matrix.sum_apply]
  refine sum_eq_zero fun C _ => ?_
  rw [submatrix_apply,blockMatrix]
  split
  · rw [crossQ,of_apply]
    split
    · rw [rawQ]
      split
      next h =>
        exact False.elim (disjoint_left.mp h.1.1 (mem_singleton_self i)
          (mem_union_right _ (mem_singleton_self i)))
      rfl
    rfl
  rfl

theorem exchange_row_independent (S : SpectralData N D j c) (i : Fin N) (e f : Signs N)
    (h : ∀ k, k ≠ i → e k = f k) : S.actualG i e = S.actualG i f := by
  have he (r : Bits N) : S.actualMat r i i = 0 := by
    simp [SpectralData.actualMat,SpectralData.fixedMat,SpectralData.varyingMat,
      randomSum,Matrix.sum_apply,Matrix.smul_apply,swapOff]
  rw [SpectralData.actualG,SpectralData.actualG,mulVec,mulVec,dotProduct,dotProduct]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · subst k
    rw [he,he,zero_mul,zero_mul]
  simp only [delVec,h k hk,SpectralData.actualMat,Matrix.add_apply,randomSum,
    Matrix.sum_apply,Matrix.smul_apply]
  congr 2
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t = i
  · subst t
    simp [SpectralData.varyingMat,Matrix.smul_apply,blocked]
  rw [h t ht]

end Paper1
