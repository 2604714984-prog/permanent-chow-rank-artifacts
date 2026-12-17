module

public import PermExit1P2.OpeningPlan
public import PermExit1P2.Uniform

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter
open scoped Topology
variable {n : ℕ}

theorem raisedChoice (e : EndPlan src) : ∃ r : RaisedRates,
    1/3 < e.span.rate ∧ e.span.rate < e.span.rate+(1-e.span.rate)*r.ρ ∧
    e.span.rate+(1-e.span.rate)*r.ρ < r.rate ∧ r.rate < 1/2 ∧ 0 < r.ρ ∧ r.stop < r.ρ := by
  let x := e.span.rate
  have a : 1/3 < x := e.order.2.1
  have b : x < 1/2 := e.order.2.2.1
  refine ⟨⟨x+(1/2-x)/2,(1/2-x)/2⟩,a,?_⟩
  dsimp only [RaisedRates.stop]
  have h : 0 < (1/2-x)/2 := by linarith
  exact ⟨by nlinarith,by nlinarith,by linarith,h,by nlinarith⟩

theorem sublinearRoom {a d C : ℝ} (_ha : 0 < a) (hb : a < 1) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^a ≤ d*n := by
  have f := (tendsto_rpow_atTop (sub_pos.mpr hb)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [f.eventually (eventually_ge_atTop (C/d)),eventually_ge_atTop 1] with n u v
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp u)
    (show 0 ≤ (n:ℝ)^a by positivity)
  change (n:ℝ)^a*C ≤ (n:ℝ)^a*((n:ℝ)^(1-a)*d) at h
  rw [← mul_assoc,← Real.rpow_add pn,add_sub_cancel,Real.rpow_one] at h
  simpa only [mul_comm] using h

theorem reserveReady (r : RaisedRates) (hr : 0 < r.ρ) (hs : r.ρ < 1)
    (T L : ℕ) : ∀ᶠ n : ℕ in atTop,
      let t := T+trialLimit n
      let k := r.reserve n
      2*t < n ∧ 1 < k ∧ r.ρ*n/4 ≤ (k:ℝ)-1 ∧
      8*power n 3 4+24+t+2*((L:ℝ)+3) < (k:ℝ)-1 ∧
      1/2 ≤ binEvent (n-t) r.ρ (k ≤ ·) := by
  let C := (T:ℝ)+2*L+40
  filter_upwards [sublinearRoom (C:=C) (by norm_num : (0:ℝ)<17/20)
    (by norm_num) (show 0 < r.ρ/16 by positivity),eventually_ge_atTop 1] with n large hn
  have pn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  let t := T+trialLimit n
  let k := r.reserve n
  let q := power n 17 20
  have low : 1 ≤ q := Real.one_le_rpow pn (by norm_num)
  have hu : power n 3 4 ≤ q := Real.rpow_le_rpow_of_exponent_le pn (by norm_num)
  have tv : (t:ℝ) ≤ T+q := by
    rw [show t = T+trialLimit n from rfl,Nat.cast_add]
    exact add_le_add le_rfl (Nat.floor_le (by linarith : 0 ≤ q))
  have l : C*q ≤ r.ρ/16*n := large
  have g : (T:ℝ)+2*L+30+10*q ≤ r.ρ/16*n := by
    unfold C at l
    linarith [mul_le_mul_of_nonneg_left low (by positivity : (0:ℝ) ≤ (T:ℝ)+2*L+30)]
  have st : 3*(t:ℝ) < n := by
    have u := mul_lt_mul_of_pos_right hs np
    have v : (T:ℝ)+q ≤ r.ρ/16*n := by linarith [Nat.cast_nonneg (α:=ℝ) L]
    linarith
  have ht : 3*t < n := by exact_mod_cast st
  have f : r.ρ*n/3 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have h : (k:ℝ) ≤ r.ρ*n/3 := Nat.floor_le (by positivity)
  have d : 1 < (k:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) T,Nat.cast_nonneg (α:=ℝ) L]
  refine ⟨show 2*t < n by omega,show 1 < k by exact_mod_cast d,?_,?_,?_⟩
  · change _ ≤ (k:ℝ)-1
    linarith [Nat.cast_nonneg (α:=ℝ) T,Nat.cast_nonneg (α:=ℝ) L]
  · change 8*power n 3 4+24+(t:ℝ)+2*((L:ℝ)+3) < (k:ℝ)-1
    linarith [Nat.cast_nonneg (α:=ℝ) T,Nat.cast_nonneg (α:=ℝ) L]
  · have size : (univ : Finset (Fin (n-t))).card = n-t := by simp
    have bound : 2*(k:ℝ) ≤ r.ρ*(univ : Finset (Fin (n-t))).card := by
      rw [size,Nat.cast_sub (by omega : t ≤ n)]
      linarith only [h,mul_lt_mul_of_pos_left st hr]
    simpa only [size] using bernHalf univ hr.le hs.le k bound

