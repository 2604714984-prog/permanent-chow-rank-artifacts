module

public import PermExit1P2.TraceStart

@[expose] public section
noncomputable section
namespace Perm86.P2.Link
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Tall Initial Filter
open scoped Topology

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {p : NumericPlan src}

theorem order (B : StrictMax A) (m : MomentScale src n b)
    (bd : Tiny.Board A (smallSpan n)) (alg : Tiny.AlgebraLaws A) (cols : ColumnLaws I L)
    (laws : P2SliceInterface A) (f : Tiny.coefficients I (A.s+smallSpan n))
    {x : ℝ} (sample : SampleScale n x) (w : prefixRoom n 3 sam)
    (price : m.tiny.constants.lex=Tiny.entropyRate) :
    let y := density B.Y.Y
    let l := momentOrder n y
    4 < l ∧ log n ≤ l ∧ (l:ℝ) ≤ m.caps.mom*√n*log n ∧
      (power n 1 4 < l → power n 1 4/3 ≤ log (1/y)) := by
  have h := (tiny16 B m.tiny bd alg cols laws f sample w price).2.2.2
  apply m.order
  refine ⟨?_,B.tinyStart.2.1⟩
  rw [one_div,log_inv] at h
  rw [← Real.exp_log B.tinyStart.1,Real.exp_le_exp]
  linarith

theorem eventualSize :
    ∀ᶠ n : ℕ in atTop, 6 ≤ Tiny.entropyRate*power n 1 4 := by
  have a := Tiny.entropyPositive.1
  have p := (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/4)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [p.eventually (eventually_ge_atTop (6/Tiny.entropyRate))] with n hn
  exact (div_le_iff₀' a).mp hn

theorem largeOrder (B : StrictMax A) (m : MomentScale src n b)
    (bd : Tiny.Board A (smallSpan n)) (alg : Tiny.AlgebraLaws A) (cols : ColumnLaws I L)
    (laws : P2SliceInterface A) (f : ∀ j, Tiny.coefficients I j)
    {x : ℝ} (sample : SampleScale n x) (w : prefixRoom n 3 sam)
    (price : m.tiny.constants.lex=Tiny.entropyRate)
    (big : 6 ≤ Tiny.entropyRate*power n 1 4)
    (joint : power n 1 4 < momentOrder n (density B.Y.Y)) :
    density B.Y.Y ≤ 6/Tiny.entropyRate*power n 3 4*pot A B.Y.Y b sam 0 := by
  have h := (order B m bd alg cols laws (f _) sample w price).2.2.2 joint
  have k := Tall.rootEntropy B (m.high 3 (.inl rfl)).prefix m.tiny w sample laws cols (f _)
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have p := Tiny.entropyPositive.1
  have v := mul_le_mul_of_nonneg_left h p.le
  have g := div_pos B.tinyStart.1 hn
  have t : Tiny.entropyRate*power n 1 4*(density B.Y.Y/n) ≤ 6*pot A B.Y.Y b sam 0 := by
    linarith only [k,mul_le_mul_of_nonneg_right v g.le,mul_le_mul_of_nonneg_right big g.le]
  have a : 0 ≤ power n 3 4 := by unfold power;positivity
  have y := mul_le_mul_of_nonneg_right t a
  have e : power n 1 4*power n 3 4 = n := by
    rw [power,power,← Real.rpow_add hn]
    norm_num
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ p]
  calc
    _ = Tiny.entropyRate*power n 1 4*(density B.Y.Y/n)*power n 3 4 := by
      rw [show ∀ x y z t : ℝ,x*y*z*t=x*z*(y*t) by intros;ring,e]
      field_simp
    _ ≤ _ := y.trans_eq (by ring)
