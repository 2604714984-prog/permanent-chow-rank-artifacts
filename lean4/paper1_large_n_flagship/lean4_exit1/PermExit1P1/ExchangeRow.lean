module

public import PermExit1P1.Weighted
public import PermExit1P1.RowBounds

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N j : ℕ} {P : LayerOp N j} {p l : ℝ}

def magnitudeLp (l : ℝ) (f : Signs N → ℝ) :=
  (∑ e, atom N * f e^l)^(1/l)

theorem weightedCap (w f : Signs N → ℝ) (hw : ∀ e, 0 ≤ w e) (hf : ∀ e, 0 ≤ f e)
    (hb : ∀ e, w e ≤ ((N:ℝ)+1)*atom N) (hl : 1 ≤ l) :
    ∑ e, w e * f e ≤ (∑ e, w e)^(1-1/l) *
      (((N:ℝ)+1)^(1/l)*magnitudeLp l f) := by
  have ht : 0 ≤ ∑ e, atom N * f e^l := sum_nonneg fun e _ =>
    mul_nonneg (by unfold atom; positivity) (rpow_nonneg (hf _) _)
  have hl' : 0 < l := by linarith
  refine (weightedPower w f hw hf hl).trans ?_
  unfold magnitudeLp
  rw [← Real.mul_rpow (by positivity) ht]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sum_nonneg fun e _ =>
    mul_nonneg (hw _) (Real.rpow_nonneg (hf _) _)) ?_ (by positivity))
    (rpow_nonneg (sum_nonneg fun _ _ => hw _) _)
  rw [Finset.mul_sum]
  exact sum_le_sum fun e _ => by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hb _) (rpow_nonneg (hf _) _)

theorem fractions (P : LayerOp N j) (hn : 0 < N) :
    ∑ i, siteFraction P i = N*meanMix P := by
  unfold siteFraction meanMix
  rw [← Finset.sum_div,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  field_simp

theorem rowCharge (hp : Projector P) (hn : 0 < N) (hj : j ≤ N)
    (h : p ∈ Set.Icc (0:ℝ) 1) (he : (N:ℝ)*p = j) (hl : 4 < l)
    (G : Fin N → Signs N → ℂ) (hg : ∀ i e, G i (siteFlip i e) = G i e)
    {B : ℝ} (hb : 0 ≤ B) (hG : ∀ i, signLp l (G i) ≤ B) :
    ‖∑ i, rowTrace P p i (G i)‖ ≤
      4*(N*(meanMix P)^(1-1/l))*(((N:ℝ)+1)^(1/l)*B) := by
  have hl' : 0 < l := by linarith
  have hp' : (0:ℝ) < N := by exact_mod_cast hn
  let t := 1-1/l
  have ht : 0 < t := sub_pos.mpr ((div_lt_one hl').mpr (by linarith))
  have hu : t ≤ 1 := sub_le_self _ (by positivity)
  have hsum := sumRoots (siteFraction P) (fun _ => by unfold siteFraction; positivity) ht hu
    (by simpa using hp')
  rw [Fintype.card_fin,fractions _ hn,mul_div_cancel_left₀ _ hp'.ne'] at hsum
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b := ∑ i, 4*(siteFraction P i)^t * (((N:ℝ)+1)^(1/l)*B)) ?_ ?_
  · refine sum_le_sum fun i _ => (exchangeCharge hp h i (hg i)).trans ?_
    have h1 := mixWeightSpec hp h i
    have h2 := weightedCap _ (fun e => ‖G i e‖) (fun e => (h1.2 e).1) (fun e => norm_nonneg _)
      (fun e => (h1.2 e).2.trans (weightBound hp hj h he e)) (by linarith : 1 ≤ l)
    rw [h1.1] at h2
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG i) (by positivity))
      (by unfold siteFraction; positivity)
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num)) (by positivity)

end Perm86.P1
