module

public import PermExit1P2.HighCut

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}
open Filter
open scoped Topology

def badTerm (a : ℝ) (n : ℕ) := n*exp (-(1/2)*power n 11 20+a*√n*log n)

theorem expPowerLimit :
    Tendsto (fun n : ℕ => n*exp (-(1/4)*power n 11 20)) atTop (𝓝 0) := by
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<11/20)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have g := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20/11) (1/4) (by norm_num)).comp t
  apply g.congr'
  filter_upwards with n
  simp only [Function.comp_apply,power,← Real.rpow_mul (Nat.cast_nonneg (α:=ℝ) n),
    show (11:ℝ)/20*(20/11)=1 by norm_num,Real.rpow_one]

theorem badLimit (a : ℝ) : Tendsto (badTerm a) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds expPowerLimit
  · filter_upwards with n
    unfold badTerm
    positivity
  filter_upwards [eventually_ge_atTop 1,High.logRoom (4*a) 0 (by norm_num : (0:ℝ)<1/20)]
    with n hn g
  have h : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have e : (n:ℝ)^((1:ℝ)/20)*√n = power n 11 20 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add h,power]
    norm_num
  have l := mul_le_mul_of_nonneg_right g (Real.sqrt_nonneg (n:ℝ))
  unfold badTerm
  apply mul_le_mul_of_nonneg_left _ h.le
  rw [Real.exp_le_exp]
  linarith only [l,e]

theorem coarseTail :
    ∀ᶠ n : ℕ in atTop, 2*exp (-power n 11 20) ≤ log n/n := by
  filter_upwards [expPowerLimit.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 2),eventually_ge_atTop 1] with n a b c
  change 2 ≤ log n at b
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : exp (-power n 11 20) ≤ exp (-(1/4)*power n 11 20) := by
    rw [Real.exp_le_exp]
    linarith [show 0 ≤ power n 11 20 by unfold power;positivity]
  rw [le_div_iff₀ hn]
  linarith only [a,b,mul_le_mul_of_nonneg_left h hn.le]

