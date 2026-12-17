module

public import PermExit1P2.QuadRoom

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter

variable {e : EndPlan src} {n T : ℕ}

def quadReady (e : EndPlan src) (n T : ℕ) :=
  Ratio.wide n T (maxPattern e T) e.span.L ∧
  16 ≤ (sam/2)^2*n ∧
  8*(1+(T:ℝ))*(32*e.quadratic.cut)^2 ≤ (sam/2)^2*n

theorem maxBound (e : EndPlan src) (T : ℕ) :
    (maxPattern e T:ℝ) ≤ (2/e.quadratic.c₃)*T := by
  have d := Quad.cThreePos e
  rw [div_mul_eq_mul_div]
  exact Nat.floor_le (by positivity)

theorem quadEventually (e : EndPlan src) (O : ℕ) :
    ∀ᶠ n : ℕ in atTop, quadReady e n (O+trialLimit n) := by
  let Z := 2/e.quadratic.c₃
  let B := 24+2*((O:ℝ)+1)+e.span.L+Z*((O:ℝ)+1)
  have d := Quad.cThreePos e
  have pz : 0 < Z := by unfold Z;positivity
  have c := samHalfRange.1
  have h : 0 < (sam/2)^2 := by positivity
  have a (C : ℝ) {v : ℝ} (pos : 0 < v) := sublinearRoom (C:=C) (by norm_num : (0:ℝ)<17/20) (by norm_num) pos
  filter_upwards [eventually_ge_atTop 1,
    a (1000*e.span.L*B) (show (0:ℝ)<1 by norm_num),
    a (8*(2+O)*(32*e.quadratic.cut)^2) h,a 16 h] with n hn h₁ h₂ h₃
  let T := O+trialLimit n
  let x := (n:ℝ)^((17:ℝ)/20)
  have u : (1:ℝ) ≤ n := by exact_mod_cast hn
  have f : 1 ≤ x := Real.one_le_rpow u (by norm_num)
  have g : power n 3 4 ≤ x := Real.rpow_le_rpow_of_exponent_le u (by norm_num)
  have t : (T:ℝ) ≤ ((O:ℝ)+1)*x := by
    unfold T
    rw [Nat.cast_add]
    have m : (trialLimit n:ℝ) ≤ x := Nat.floor_le (by linarith : 0 ≤ x)
    linarith [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) O)]
  have m : (maxPattern e T:ℝ) ≤ Z*(((O:ℝ)+1)*x) :=
    (maxBound e T).trans (mul_le_mul_of_nonneg_left t pz.le)
  refine ⟨?_,(show (16:ℝ) ≤ 16*x by linarith).trans h₃,?_⟩
  · rw [one_mul,mul_assoc] at h₁
    apply le_trans _ h₁
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change 4*power n 3 4+20+2*(T:ℝ)+e.span.L+maxPattern e T ≤ B*x
    unfold B
    linarith [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) e.span.L)]
  · rw [mul_right_comm _ ((32*e.quadratic.cut)^2)] at h₂
    apply le_trans _ h₂
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change 8*(1+(T:ℝ)) ≤ 8*(2+O)*x
    linarith

