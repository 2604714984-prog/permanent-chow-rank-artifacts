module

public import PermExit1P1.TraceCost

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N D j : ℕ} {P : LayerOp N j} {l c : ℝ}
namespace SpectralData
variable (S : SpectralData N D j c)

theorem spectralTrace (hp : Projector P) (hn : 0 < N)
    (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (hl : 4 < l)
    (G : Fin N → Signs N → ℂ) (hg : ∀ i e, G i (siteFlip i e) = G i e) (a : ℂ) :
    ‖normalized (P*S.residual)‖ ≤ S.spectralError hn l G a
      (densityOf P.mulVecLin.range) (meanMix P) := by
  have hj : j ≤ N := by omega
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  let p := (j:ℝ)/N
  have h : p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold p; positivity,(div_le_one hN).mpr (by exact_mod_cast hj)⟩
  have he : (N:ℝ)*p = j := mul_div_cancel₀ _ hN.ne'
  have hh := exchangeCostBounds hn hl G
  have h1 := singleExchange hp hn hj h he hl G hg hh.1 hh.2.1 hh.2.2
  have h2 := S.splitRemainder hp (by linarith : 1 ≤ l) p G a
  have h3 := S.projectionReduction P hp.1 hp.2 lo hi
  let t := normalized (P*(S.exchangeTerm+S.higherTerms))
  have ha : |S.projectedLoss P| ≤ |S.projectedLoss P-t.re| + ‖t‖ := by
    have hb := abs_add_le (S.projectedLoss P-t.re) t.re
    rw [sub_add_cancel] at hb
    exact hb.trans (add_le_add le_rfl (Complex.abs_re_le_norm _))
  rw [S.residualReal hp]
  refine ha.trans ((add_le_add h3 h2).trans ?_)
  unfold spectralError
  change _ ≤ _ + _ + 4*((N:ℝ)+1)^(1/l)*exchangeCost hn l G*
    twoScales N l (densityOf P.mulVecLin.range) (meanMix P)
  unfold p at *
  linarith only [h1]


theorem spectralDensity (hp : Projector P) (hn : 0 < N)
    (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (hl : 4 < l)
    (G : Fin N → Signs N → ℂ) (hg : ∀ i e, G i (siteFlip i e) = G i e) (a : ℂ)
    {W : Space N D} (hw : S.Q.mulVecLin.range ≤ W) :
    let v := densityOf P.mulVecLin.range
    let τ := meanMix P
    let E := S.spectralError hn l G a
    ‖normalized (P*S.residual)‖ ≤ E v τ ∧
    ‖normalized S.residual‖ = schatten 4 (1-S.output)^4 ∧
    v - E v τ ≤ densityOf (productSpace W P.mulVecLin.range) ∧
    meanMix (1-P) = τ ∧
    v - E (1-v) τ - schatten 4 (1-S.output)^4 ≤ densityOf (productSpace W P.mulVecLin.range) := by
  intro v τ E
  obtain ⟨hd,ht,hv⟩ := S.densityBounds hw P hp.1 hp.2
  have h1 := S.spectralTrace hp hn lo hi hl G hg a
  have h2 := S.spectralTrace hp.compl hn lo hi hl G hg a
  have h3 := S.lossSchatten
  refine ⟨h1,?_,?_,ht,?_⟩
  · rw [S.fullTraceLoss,h3,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  · rw [S.residualReal hp] at h1
    exact (sub_le_sub_left ((min_le_left _ _).trans h1) _).trans hd
  · rw [S.residualReal hp.compl,hv,ht] at h2
    rw [sub_sub,← h3]
    exact (sub_le_sub_left ((min_le_right _ _).trans (add_le_add h2 le_rfl)) _).trans hd

end SpectralData

end Perm86.P1
