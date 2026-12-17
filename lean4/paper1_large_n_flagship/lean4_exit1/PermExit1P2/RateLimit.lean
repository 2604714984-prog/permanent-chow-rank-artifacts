module

public import PermExit1P2.RateLog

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

variable {e : EndPlan src}
def width (e : EndPlan src) (O n : ℕ) := (2+2/e.quadratic.c₃)*((O:ℝ)+1)*shrink n

theorem spread (e : EndPlan src) (O : ℕ) (hn : 1 ≤ n) :
    let T := O+trialLimit n
    ((T:ℝ)+maxPattern e T+1)/n ≤ width e O n := by
  let D := (2+2/e.quadratic.c₃)*((O:ℝ)+1)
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

def rate (e : EndPlan src) := 4*unitCost e*sizeRate e*siteBudget e

def extraCost (e : EndPlan src) (Q D w : ℝ) (n : ℕ) :=
  Q*w+(2+Q*w)*(unitCost e*setEnvelope e (sizeRate e) n+60*D*w)+
    Q*w*unitCost e*siteBudget e

theorem costLimit (e : EndPlan src) (Q D : ℝ) (O : ℕ) :
    Tendsto (fun n => rootLog n*extraCost e Q D (width e O n) n) atTop (𝓝 (rate e)) := by
  let k := (2+2/e.quadratic.c₃)*((O:ℝ)+1)
  have a : Tendsto shrink atTop (𝓝 0) := by
    unfold shrink
    simpa only [power,neg_div,Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/20)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have l := shrinkLog.const_mul k
  have g := (((l.const_mul Q).add ((((a.const_mul k).const_mul Q).const_add 2).mul
    (((envelopeLog e (sizeRate e)).const_mul (unitCost e)).add
      (l.const_mul (60*D))))).add (((l.const_mul Q).mul_const (unitCost e)).mul_const (siteBudget e)))
  convert g.congr' _ using 1
  · congr 1
    unfold rate
    ring
  filter_upwards with n
  unfold extraCost width k
  ring
