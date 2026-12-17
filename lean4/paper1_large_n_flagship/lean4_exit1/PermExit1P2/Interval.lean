module

public import PermExit1P2.TreePlan

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter

theorem harmonicLog {a b : ℕ} (h : 0 < a) (hab : a ≤ b) :
    log b-log a ≤ ∑ i ∈ Ico a b, 1/(i:ℝ) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have p : (0:ℝ) < k := by exact_mod_cast (h.trans_le hk)
    have step : log ((k:ℝ)+1)-log k ≤ 1/(k:ℝ) := by
      rw [← Real.log_div (by positivity) p.ne']
      apply (Real.log_le_sub_one_of_pos (by positivity)).trans_eq
      rw [add_div,div_self p.ne']
      ring
    rw [sum_Ico_succ_top hk,Nat.cast_add,Nat.cast_one]
    linarith

theorem trialRoom (T : ℕ) :
    ∀ᶠ n : ℕ in atTop, T ≤ firstTrial n ∧ 1 ≤ firstTrial n ∧ firstTrial n < trialLimit n ∧
      log n/40 ≤ ∑ i ∈ Ico (firstTrial n) (trialLimit n), 1/(i:ℝ) ∧ 0 < log n/40 := by
  have nat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have f := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<4/5)).comp nat
  have g := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/40)).comp nat
  filter_upwards [f.eventually (eventually_ge_atTop (T:ℝ)),g.eventually (eventually_ge_atTop 4),
    eventually_ge_atTop 2] with n ht hq hn
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have pn : (0:ℝ) < n := by linarith
  let x := power n 4 5
  let y := power n 1 40
  have a : 1 ≤ x := Real.one_le_rpow hn'.le (by norm_num)
  have d : 4 ≤ y := hq
  have b : x ≤ firstTrial n := Nat.le_ceil _
  have c : (firstTrial n:ℝ) < x+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
  have pf : (1:ℝ) ≤ firstTrial n := a.trans b
  have hf : 1 ≤ firstTrial n := by exact_mod_cast pf
  have u : power n 17 20 < (trialLimit n:ℝ)+1 := Nat.lt_floor_add_one _
  have he : power n 17 20 = x*y*y := by
    unfold x y power
    rw [← Real.rpow_add pn,← Real.rpow_add pn]
    norm_num
  have size : (firstTrial n:ℝ)*y ≤ trialLimit n := by
    rw [he] at u
    have y₀ : 0 < y := by linarith
    have g₁ := mul_le_mul_of_nonneg_left d (show 0 ≤ x*y by nlinarith)
    have g₂ := mul_le_mul_of_nonneg_right c.le y₀.le
    linarith [mul_le_mul_of_nonneg_right a y₀.le]
  have gap : (firstTrial n:ℝ) < trialLimit n :=
    lt_of_lt_of_le (by nlinarith) size
  have ht' : firstTrial n < trialLimit n := by exact_mod_cast gap
  have pp : (0:ℝ) < firstTrial n := by linarith
  have l := Real.log_le_log (mul_pos pp (show 0 < y by linarith)) size
  rw [Real.log_mul pp.ne' (show y ≠ 0 by linarith),show y=(n:ℝ)^(1/40:ℝ) from rfl,
    Real.log_rpow pn] at l
  have t : (T:ℝ) ≤ firstTrial n := le_trans ht b
  exact ⟨by exact_mod_cast t,hf,ht',by linarith [harmonicLog hf ht'.le],
    div_pos (Real.log_pos hn') (by norm_num)⟩

