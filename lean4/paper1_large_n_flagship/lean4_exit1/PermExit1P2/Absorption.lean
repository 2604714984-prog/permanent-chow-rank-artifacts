module

public import PermExit1P2.ReturnScale
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

variable {src : P2NumericInterface} {p : NumericPlan src} {n : ℕ}

def LocalNumeric.coarse (a : LocalNumeric p n) : CoarseScale src n :=
  p.end.base.three.coarse rfl n
    (p.end.base.large.trans ((le_max_right 3 _).trans (p.base.trans a.large)))

theorem SampleScale.logHuge {x : ℝ} (a : SampleScale n x) : 8000 < log n := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := a.head.1; omega)
  have h : (1:ℝ) ≤ sam*n := by
    have h := (Nat.le_floor_iff (by unfold sam; positivity : 0 ≤ sam*n)).mp a.sample.1
    simpa using h
  have hp : 0 < sam := by unfold sam; positivity
  have hl := Real.log_le_log (by norm_num) h
  rw [Real.log_one, Real.log_mul hp.ne' hn.ne', sam, Real.log_zpow] at hl
  push_cast at hl
  linarith [Real.log_two_gt_d9]

theorem coarseAbsorb (a : LocalNumeric p n) {B A : ℝ}
    (big : power n (-1) 8 ≤ B) (hA : A ≤ 5*power n 3 4) :
    A*a.coarse.caps.big*log n/n ≤ B/2 := by
  have hn : (0:ℝ) < n := by
    have h := a.all.quad.sel.tree.raised.head.1
    exact_mod_cast (show 0 < n by omega)
  have ht := a.all.quad.sel.tree.raised.logHuge
  have hlog : 0 ≤ log n := by linarith
  have hc := a.coarse.trace.2.2.1
  have h := a.coarse.absorb.1
  have h₁ : a.coarse.caps.big * power n (-1) 20 ≤ 1/2 := by
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (by unfold power; positivity)) hc.le) h
  have h₂ : 5*log n ≤ power n 3 40 := by
    unfold power
    rw [Real.rpow_def_of_pos hn]
    have hx : 0 ≤ log n * (3/40) := by positivity
    nlinarith only [quadratic_le_exp_of_nonneg hx, hx,
      mul_nonneg hlog (show 0 ≤ log n-8000 by linarith)]
  have h₃ : power n 3 4 * power n 3 40 / (n:ℝ) =
      power n (-1) 8 * power n (-1) 20 := by
    unfold power
    rw [← Real.rpow_add hn, ← Real.rpow_add hn, div_eq_iff hn.ne',
      ← Real.rpow_add_one hn.ne']
    norm_num
  calc
    _ ≤ 5*power n 3 4*a.coarse.caps.big*log n/n := by gcongr
    _ = power n 3 4*(5*log n)/n*a.coarse.caps.big := by ring
    _ ≤ power n 3 4*power n 3 40/n*a.coarse.caps.big := by
      have hz : 0 ≤ power n 3 4 := by unfold power; positivity
      gcongr
    _ = power n (-1) 8 * (a.coarse.caps.big*power n (-1) 20) := by rw [h₃]; ring
    _ ≤ power n (-1) 8*(1/2) := mul_le_mul_of_nonneg_left h₁ (by unfold power; positivity)
    _ ≤ B/2 := by linarith

theorem smallAbsorb {A B n : ℝ} (hn : 2 ≤ n) (hB : 0 ≤ B) (hA : A ≤ n) :
    A*B/n^2 ≤ B/2 := by
  rw [div_le_iff₀ (by nlinarith : 0 < n^2)]
  nlinarith only [mul_le_mul_of_nonneg_right hA hB,
    mul_le_mul_of_nonneg_right (by nlinarith : 2*n ≤ n^2) hB]
