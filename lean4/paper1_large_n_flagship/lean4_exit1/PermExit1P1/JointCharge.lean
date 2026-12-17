module

public import PermExit1P1.ExchangeRow

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N j : ℕ} {P : LayerOp N j} {p l : ℝ}

def jointValue (G : Fin N → Signs N → ℂ) (e : Signs N) :=
  fourNorm (fun i => G i e)

theorem jointPos (G : Fin N → Signs N → ℂ) (e : Signs N) : 0 ≤ jointValue G e := by
  unfold jointValue fourNorm
  positivity

theorem jointValuePow (G : Fin N → Signs N → ℂ) (e : Signs N) :
    (jointValue G e)^4 = ∑ i, ‖G i e‖^4 := by
  unfold jointValue fourNorm
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem jointChargeBase (hp : Projector P) (hn : 0 < N)
    (h : p ∈ Set.Icc (0:ℝ) 1)
    (G : Fin N → Signs N → ℂ) (hg : ∀ i e, G i (siteFlip i e) = G i e) :
    ‖∑ i, rowTrace P p i (G i)‖ ≤ 4 * ((N*meanMix P)^(3/4:ℝ) *
      (∑ e, weightAt P p e * (jointValue G e)^4)^((1:ℝ)/4)) := by
  have h1 := weightedPower (fun z : Fin N × Signs N => mixWeight P p z.1 z.2)
    (fun z => ‖G z.1 z.2‖) (fun z => ((mixWeightSpec hp h z.1).2 z.2).1)
    (fun _ => norm_nonneg _) (by norm_num : (1:ℝ) ≤ 4)
  simp only [Fintype.sum_prod_type,(mixWeightSpec hp h _).1,fractions P hn,
    show (1:ℝ)-1/4 = 3/4 by norm_num,rpow_ofNat] at h1
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => exchangeCharge hp h i (hg i)).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ?_ ?_ (by norm_num)) (by unfold meanMix;positivity))) (by norm_num)
  · exact sum_nonneg fun i _ => sum_nonneg fun e _ =>
      mul_nonneg (((mixWeightSpec hp h i).2 e).1) (by positivity)
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  rw [jointValuePow,Finset.mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    ((mixWeightSpec hp h i).2 e).2 (by positivity)

theorem jointCharge (hp : Projector P) (hn : 0 < N) (hj : j ≤ N)
    (h : p ∈ Set.Icc (0:ℝ) 1) (he : (N:ℝ)*p = j) (hl : 4 < l)
    (G : Fin N → Signs N → ℂ) (hg : ∀ i e, G i (siteFlip i e) = G i e) :
    ‖∑ i, rowTrace P p i (G i)‖ ≤ 4 * ((N*meanMix P)^(3/4:ℝ) *
      (densityOf P.mulVecLin.range^(1/4-1/l) *
        (((N:ℝ)+1)^(1/l)*magnitudeLp l (jointValue G)))) := by
  have hw := weightPositive hp h
  have hu := weightedCap (weightAt P p) (fun e => (jointValue G e)^4) hw (fun e => by positivity)
    (weightBound hp hj h he) (show 1 ≤ l/4 by linarith)
  have hl' : 0 < l := by linarith
  refine (jointChargeBase hp hn h G hg).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (by unfold meanMix;positivity)) (by norm_num))
  refine (Real.rpow_le_rpow (sum_nonneg fun e _ => mul_nonneg (hw _) (by positivity : 0 ≤
    (jointValue G e)^4)) hu (by norm_num : (0:ℝ) ≤ 1/4)).trans (le_of_eq ?_)
  rw [weightTotal hp]
  unfold magnitudeLp
  simp only [← Real.rpow_natCast_mul (jointPos G _),Nat.cast_ofNat,
    mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  have hv : 0 ≤ densityOf P.mulVecLin.range := by unfold densityOf; positivity
  have hs : 0 ≤ ∑ e, atom N * (jointValue G e)^l := sum_nonneg fun e _ =>
    mul_nonneg (by unfold atom; positivity) (Real.rpow_nonneg (jointPos _ _) _)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hv,
    ← Real.rpow_mul (by positivity : (0:ℝ) ≤ N+1),← Real.rpow_mul hs,
    show (1-1/(l/4))*(1/4) = 1/4-1/l by field_simp,
    show 1/(l/4)*(1/4) = 1/l by field_simp]

end Perm86.P1
