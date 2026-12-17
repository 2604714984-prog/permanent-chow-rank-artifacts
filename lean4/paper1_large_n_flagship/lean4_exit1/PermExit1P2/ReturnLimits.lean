module

public import PermExit1P2.LogLimit
public import PermExit1P2.ReturnBuild

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter
open scoped Topology

theorem tailEnvelopeLimit :
    Tendsto (fun n : ℕ => 4*((n:ℝ)^2*exp (-2*power n 1 3))) atTop (𝓝 0) := by
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have g := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 2 (by norm_num)).comp t).const_mul 4
  rw [mul_zero] at g
  apply g.congr'
  filter_upwards with n
  simp only [Function.comp_apply,power,← Real.rpow_mul (Nat.cast_nonneg (α:=ℝ) n),
    show (1:ℝ)/3*6=2 by norm_num,Real.rpow_two]

theorem tailEstimate {n T H : ℕ} (ht : 1 ≤ T) (hu : T+H ≤ n) :
    (n:ℝ)*tailCap n T H ≤ 4*((n:ℝ)^2*exp (-2*power n 1 3)) := by
  let m := max T H
  have hm : m ≤ n := by unfold m;omega
  have p : (0:ℝ) < m := by exact_mod_cast (show 0 < m by unfold m;omega)
  have u : (m:ℝ) ≤ n := by exact_mod_cast hm
  have hn := p.trans_le u
  have e : power n 4 3 = power n 1 3*n := by
    rw [power,power,← Real.rpow_add_one hn.ne'];norm_num
  have f : 0 ≤ power n 1 3 := by unfold power;positivity
  have g : exp (-2*power n 4 3/m) ≤ exp (-2*power n 1 3) := by
    rw [exp_le_exp,div_le_iff₀ p,e]
    linarith only [mul_le_mul_of_nonneg_left u f]
  have v : (T:ℝ)+1 ≤ 2*n := by
    exact_mod_cast (show T+1 ≤ 2*n by omega)
  unfold tailCap
  rw [← mul_assoc,← mul_assoc]
  conv_rhs => rw [← mul_assoc]
  exact mul_le_mul (by linarith only [mul_le_mul_of_nonneg_left v hn.le]) g
    (by positivity) (by positivity)

def endRemainder (e : EndPlan src) (O : ℕ) (C : ℝ) (n : ℕ) :=
  let T := O+trialLimit n
  let H := maxPattern e T
  C*(n*tailCap n T H+((T:ℝ)+H+1)/n+1/√(log n)+logProducts n)

theorem timeLimit (e : EndPlan src) (O : ℕ) :
    Tendsto (fun n => let T := O+trialLimit n
                      ((T:ℝ)+maxPattern e T+1)/n) atTop (𝓝 0) := by
  let D := (2+2/e.quadratic.c₃)*((O:ℝ)+1)
  have a : Tendsto shrink atTop (𝓝 0) := by
    unfold shrink
    simpa only [power,neg_div,Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/20)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have g := a.const_mul D
  rw [mul_zero] at g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
  · filter_upwards with n
    dsimp only
    positivity
  filter_upwards [eventually_ge_atTop 1] with n hn
  let T := O+trialLimit n
  let x := power n 17 20
  have u : (1:ℝ) ≤ n := by exact_mod_cast hn
  have f : 1 ≤ x := Real.one_le_rpow u (by norm_num)
  have p : (0:ℝ) < n := by linarith
  have y : shrink n*n = x := by
    unfold x shrink power
    rw [← Real.rpow_add_one p.ne'];norm_num
  have t : (T:ℝ) ≤ ((O:ℝ)+1)*x := by
    unfold T
    rw [Nat.cast_add]
    have m : (trialLimit n:ℝ) ≤ x := Nat.floor_le (by linarith : 0 ≤ x)
    linarith [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) O)]
  have h := Quad.cThreePos e
  have b := (maxBound e T).trans (mul_le_mul_of_nonneg_left t (by positivity))
  change ((T:ℝ)+maxPattern e T+1)/n ≤ D*shrink n
  rw [div_le_iff₀ p,mul_assoc,y]
  unfold D
  linarith [show 0 ≤ O*x by exact mul_nonneg (by positivity) (by linarith)]

