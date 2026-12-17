module

public import PermExit1P2.ReadUnion
public import PermExit1P2.ReturnLimits

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Starting Quad Filter
open scoped Topology

def rootLog (n : ℕ) := √(log n)

theorem timesLog {s : ℝ} (h : 0 < s) :
    Tendsto (fun n : ℕ => rootLog n*(n:ℝ)^(-s)) atTop (𝓝 0) := by
  simpa only [rootLog,Real.sqrt_eq_rpow] using logMonomial (1/2) s h

theorem small (s : ℝ) (h : 0 < s) : Tendsto (fun n => power n (-1) s) atTop (𝓝 0) := by
  simpa only [power,neg_div,Function.comp_def] using
    (tendsto_rpow_neg_atTop (by simpa using h : (0:ℝ)<1/s)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem meshLimit : Tendsto mesh atTop (𝓝 0) := by
  have a := small 4 (by norm_num)
  have b : Tendsto shrink atTop (𝓝 0) := by
    unfold shrink
    simpa only [power,neg_div,Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/20)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have g := (((a.const_mul 4).add
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul 10)).add (b.const_mul 2)).const_mul 8
  unfold mesh
  simpa only [mul_zero,add_zero,Pi.inv_apply,shrink] using g

theorem meshLog : Tendsto (fun n => rootLog n*mesh n) atTop (𝓝 0) := by
  have g := ((((timesLog (s:=1/4) (by norm_num)).const_mul 4).add
    ((timesLog (s:=1) (by norm_num)).const_mul 10)).add
      ((timesLog (s:=3/20) (by norm_num)).const_mul 2)).const_mul 8
  simp only [mul_zero,add_zero] at g
  apply g.congr'
  filter_upwards with n
  simp only [Real.rpow_neg_one,mesh,power,neg_div]
  ring

theorem shrinkLog : Tendsto (fun n => rootLog n*shrink n) atTop (𝓝 0) := by
  simpa only [shrink,power,neg_div] using timesLog (s:=3/20) (by norm_num)

theorem envelopeLog (e : EndPlan src) (C : ℝ) :
    Tendsto (fun n => rootLog n*setEnvelope e C n) atTop (𝓝 (2*C*siteBudget e)) := by
  have k := ((meshLog.mul_const (siteBudget e)).add
    ((meshLimit.const_add 1).mul ((shrinkLog.const_mul 2).mul_const (siteFactor e)))).add_const
      (2*C*siteBudget e)
  simp only [mul_zero,zero_mul,add_zero,zero_add] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have p := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n)
  unfold rootLog setEnvelope
  field_simp
