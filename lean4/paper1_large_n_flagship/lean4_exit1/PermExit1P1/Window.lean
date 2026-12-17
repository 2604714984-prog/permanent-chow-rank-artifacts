module

public import PermExit1P1.Comparison

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N n D j : ℕ} {l w c L : ℝ}

theorem windowTransfer (S : SpectralData N D j c) (hw : 0 < w)
    (hn : boundaryIndex D w ≤ n) (hN : (n:ℝ)/2 ≤ N) (hN' : N ≤ 2*n)
    (hj : |(j:ℝ)-N/2| ≤ w*(n:ℝ)^(3/4:ℝ)) (hl : 4 < l) (hlog : log n ≤ l)
    (G : Fin N → Signs N → ℂ) (hg : ∀ i e, G i (siteFlip i e) = G i e)
    (hb : S.analyticCost (centralBand hw hn hN hj).1 l G ≤ L)
    (W : Space N D) (V : Space N j) (him : S.Q.mulVecLin.range ≤ W) :
    let P := ortho V
    let C := combinedCost D c L
    let E := relativeError N j l C
    let v := densityOf V
    let τ := meanMix P
    0 < C ∧
    ‖normalized (P*S.residual)‖ ≤ E v τ ∧
    ‖normalized S.residual‖ ≤ C*(l/N)^2 ∧
    v - E v τ ≤ densityOf (productSpace W V) ∧
    meanMix (1-P) = τ ∧
    v - E (1-v) τ - C*(l/N)^2 ≤ densityOf (productSpace W V) := by
  intro P C E v τ
  obtain ⟨hp,lo,hi⟩ := centralBand hw hn hN hj
  obtain ⟨hP,hV⟩ := orthoSpec V
  have hs := S.spectralDensity hP hp lo hi hl G hg S.exchangeZero him
  have hv := (S.densityBounds him P hP.1 hP.2).2.2
  change (ortho V).mulVecLin.range = V at hV
  unfold P at hv
  rw [hV] at hs hv
  have h0 : 0 ≤ densityOf V := by unfold densityOf; positivity
  have h1 : 0 ≤ 1-densityOf V := by rw [← hv];unfold densityOf; positivity
  have ht : 0 ≤ meanMix (ortho V) := by unfold meanMix; positivity
  have a := S.priceUpper hp lo hi hN' hl hlog G hb h0 ht
  have b := S.priceUpper hp lo hi hN' hl hlog G hb h1 ht
  have h := S.fullCost hp lo hi hl G hb
  have hL := (S.costComponents hp hl G hb).1
  obtain ⟨h2,h3,h4,h5,h6⟩ := hs
  exact ⟨(S.combine lo hi hL).1,h2.trans a,h3.le.trans h,
    (sub_le_sub_left a _).trans h4,h5,(sub_le_sub (sub_le_sub_left b _) h).trans h6⟩

end Perm86.P1
