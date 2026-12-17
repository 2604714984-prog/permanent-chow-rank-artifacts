module

public import PermExit1P1.FixedWeight

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


variable {ι : Type} [Fintype ι]

def linearSign (a : ι → ℝ) (e : ι → Bool) := ∑ i, a i * signR (e i)

variable [DecidableEq ι]

theorem signMGF (a : ι → ℝ) (t : ℝ) :
    ∑ e, exp (t*linearSign a e) ≤ (Fintype.card (ι → Bool):ℝ) *
      exp (t^2*(∑ i, (a i)^2)/2) := by
  classical
  have eq : t^2*(∑ i, (a i)^2)/2 = ∑ i, (t*a i)^2/2 := by
    simp only [mul_pow,div_eq_mul_inv,← Finset.mul_sum,← Finset.sum_mul]
  rw [eq,exp_sum]
  simp only [linearSign,Finset.mul_sum,exp_sum]
  rw [← Fintype.prod_sum (fun i b => exp (t*(a i * signR b)))]
  have e : (Fintype.card (ι → Bool):ℝ) = ∏ _i : ι, (2:ℝ) := by simp
  rw [e,← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => (exp_pos _).le) fun i _ => ?_
  rw [Fintype.sum_bool]
  simpa [signR,Real.cosh_eq] using
    (show exp (t*a i)+exp (-(t*a i)) ≤ 2*exp ((t*a i)^2/2) by
      have h := cosh_le_exp_half_sq (t*a i)
      rw [Real.cosh_eq] at h
      linarith)

theorem powerEnvelope {l b : ℝ} (hl : 2 ≤ l) (hb : 0 < b) (y : ℝ) :
    |y|^l ≤ b^l * exp (-l) * (exp (l/b*y)+exp (-(l/b)*y)) := by
  have h : |y|/b ≤ exp (|y|/b-1) := by simpa using add_one_le_exp (|y|/b-1)
  have ha := rpow_le_rpow (by positivity) h (by linarith : 0 ≤ l)
  rw [Real.div_rpow (abs_nonneg _) hb.le,← Real.exp_mul,div_le_iff₀ (by positivity),
      show (|y|/b-1)*l = -l+l/b*|y| by ring,exp_add,mul_comm _ (b^l),← mul_assoc] at ha
  apply ha.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos hy,mul_neg,neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem realSignMoment {l b : ℝ} (hl : 2 ≤ l) (hb : 0 < b) (a : ι → ℝ)
    (ha : l*(∑ i, (a i)^2) ≤ b^2) :
    ∑ e, |linearSign a e|^l ≤ 2*Fintype.card (ι → Bool)*b^l := by
  have h := sum_le_sum (s := univ) (fun e _ => powerEnvelope hl hb (linearSign a e))
  rw [← Finset.mul_sum,sum_add_distrib] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (signMGF a (l/b))
    (signMGF a (-(l/b)))) (by positivity)).trans ?_)
  rw [neg_sq,← two_mul]
  have he : (l/b)^2 * (∑ i, (a i)^2) / 2 ≤ l := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ l by linarith)]
  have hh := Real.exp_le_exp.mpr he
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity)).trans ?_
  rw [exp_neg]
  field_simp
  exact le_rfl

def rad (a : ι → ℂ) (e : ι → Bool) := ∑ i, (signR (e i):ℂ) * a i
def energy (a : ι → ℂ) := ∑ i, ‖a i‖^2

theorem signMoment {l : ℝ} (hl : 2 ≤ l) (a : ι → ℂ) :
    ∑ e, ‖rad a e‖^l ≤ Fintype.card (ι → Bool) *
      (4*√l)^l * (energy a)^(l/2) := by
  have hl' : 0 < l := by linarith
  have H : 0 ≤ energy a := sum_nonneg fun i _ => sq_nonneg _
  rcases H.eq_or_lt with h|h
  · have e (i) : a i = 0 := by
      have e1 : ‖a i‖^2 ≤ energy a :=
        single_le_sum (f := fun j => ‖a j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (a i)])
    simp [rad,e,energy,Real.zero_rpow hl'.ne',Real.zero_rpow (by positivity : l/2 ≠ 0)]
  let b := √l*√(energy a)
  have hb : 0 < b := by unfold b; positivity
  have he : b^2 = l*energy a := by
    unfold b
    rw [mul_pow,sq_sqrt hl'.le,sq_sqrt h.le]
  let u (i) := (a i).re
  let v (i) := (a i).im
  have eq : energy a = (∑ i, (u i)^2) + ∑ i, (v i)^2 := by
    simp only [energy,u,v,Complex.sq_norm,Complex.normSq_apply,sum_add_distrib]
    simp only [sq]
  have hu := realSignMoment hl hb u (by
    rw [he,eq]; gcongr; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
  have hv := realSignMoment hl hb v (by
    rw [he,eq]; gcongr; exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))
  have hp (e) : ‖rad a e‖^l ≤ (2:ℝ)^l * (|linearSign u e|^l + |linearSign v e|^l) := by
    have er : (rad a e).re = linearSign u e := by
      unfold rad
      rw [show ∀ g : ι → ℂ, (∑ i, g i).re = ∑ i,(g i).re from
        fun g => map_sum Complex.reCLM g _]
      simp [linearSign,u,mul_comm]
    have ei : (rad a e).im = linearSign v e := by
      unfold rad
      rw [show ∀ g : ι → ℂ, (∑ i, g i).im = ∑ i,(g i).im from
        fun g => map_sum Complex.imCLM g _]
      simp [linearSign,v,mul_comm]
    have hn := Complex.norm_le_abs_re_add_abs_im (rad a e)
    rw [er,ei] at hn
    rcases le_total |linearSign u e| |linearSign v e| with e1|e1
    · have ht := Real.rpow_le_rpow (norm_nonneg _) (by linarith :
        ‖rad a e‖ ≤ 2*|linearSign v e|) hl'.le
      rw [Real.mul_rpow (by norm_num) (by positivity)] at ht
      exact ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
    have ht := Real.rpow_le_rpow (norm_nonneg _) (by linarith :
        ‖rad a e‖ ≤ 2*|linearSign u e|) hl'.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  refine (sum_le_sum (s := univ) (fun e _ => hp e)).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add hu hv) (by positivity)).trans ?_
  have h4 : 4 ≤ (2:ℝ)^l := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hl
    norm_num at hh
    exact hh
  have hr : b^l = (√l)^l * (energy a)^(l/2) := by
    unfold b
    rw [Real.mul_rpow (by positivity) (by positivity),Real.sqrt_eq_rpow (energy a),
      ← Real.rpow_mul h.le,one_div,inv_mul_eq_div]
  rw [hr,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity),
    show (4:ℝ) = 2*2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  linear_combination (2:ℝ)^l * (Fintype.card (ι → Bool):ℝ) * (√l)^l * (energy a)^(l/2) * h4

end Perm86.P1
