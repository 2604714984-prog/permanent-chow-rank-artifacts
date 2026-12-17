module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset Real
noncomputable section
namespace Perm86.P1.Hypergeom

def bern (p t : ℝ) := 1-p+p*exp t

def tilt (p t : ℝ) := p*exp t / bern p t

theorem bernPos {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    0 < bern p t := by
  rcases hp.1.eq_or_lt with h|h
  · simp [bern, ← h]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2) (by positivity)

theorem bernDeriv (p t : ℝ) : HasDerivAt (bern p) (p*exp t) t :=
  ((Real.hasDerivAt_exp t).const_mul p).const_add (1-p)

theorem logBernDeriv {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (fun x => log (bern p x)) (tilt p t) t :=
  (bernDeriv p t).log (bernPos hp t).ne'

theorem logBernSecond {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (tilt p) (tilt p t*(1-tilt p t)) t ∧ tilt p t*(1-tilt p t) ≤ 1/4 := by
  constructor
  · convert ((Real.hasDerivAt_exp t).const_mul p).div (bernDeriv p t)
      (bernPos hp t).ne' using 1
    · rfl
    unfold tilt
    have h := bernPos hp t
    field_simp
  · nlinarith [sq_nonneg (tilt p t - 1/2)]

theorem slopeBound {f d : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (d t) t)
    {t C : ℝ} (ht : 0 ≤ t) (hb : ∀ x, 0 ≤ x → d x ≤ C) :
    f t - f 0 ≤ C*t := by
  rcases ht.eq_or_lt with e|e
  · simp [← e]
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f d e
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  rw [sub_zero] at he
  exact (div_le_iff₀ e).mp (he ▸ hb x hx.1.le)

theorem hoeffding {p t : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    log (bern p t) ≤ p*t + t^2/8 := by
  have hb (x : ℝ) (hx : 0 ≤ x) : tilt p x - (p + 2*x/8) ≤ 0 := by
    have h := slopeBound (fun y => (logBernSecond hp y).1) hx
      (fun y _ => (logBernSecond hp y).2)
    simp [tilt, bern] at h
    unfold tilt bern
    linarith
  have hd (x : ℝ) : HasDerivAt (fun y => log (bern p y) - (p*y+y^2/8))
      (tilt p x - (p + 2*x/8)) x := by
    convert (logBernDeriv hp x).sub (((hasDerivAt_id' x).const_mul p).add
      (((hasDerivAt_id' x).pow 2).div_const 8)) using 1
    norm_num
  have h := slopeBound hd ht hb
  simpa [bern, sub_nonpos] using h

end Perm86.P1.Hypergeom
