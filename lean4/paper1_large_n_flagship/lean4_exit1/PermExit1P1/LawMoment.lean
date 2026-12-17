module

public import PermExit1P1.MeanCap

@[expose] public section

open Finset Matrix Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace Perm86.P1

variable {N : ℕ} {l b : ℝ}

theorem realLawMoment (g : Bool) (hl : 2 ≤ l) (hb : 0 < b) (a : Fin N → ℝ)
    (ha : l*(∑ i,(a i)^2) ≤ b^2) :
    MeanCap (vectorLaw N g) (fun y => |linForm a y|^l) (2*b^l) := by
  have h (t) (he : t^2 = (l/b)^2) :
      MeanCap (vectorLaw N g) (fun y => exp (t*linForm a y)) (exp l) := by
    refine ⟨(vectorMGF g a t).1,(vectorMGF g a t).2.trans (exp_le_exp.mpr ?_)⟩
    rw [he]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ l by linarith)]
  have u := ((h (l/b) rfl).plus (h (-(l/b)) (neg_sq _))).scale
    (by positivity : 0 ≤ b^l * exp (-l))
  rw [exp_neg,show b^l*(exp l)⁻¹*(exp l + exp l) = 2*b^l by field_simp;ring] at u
  simp only [← exp_neg] at u
  exact u.down (by unfold linForm; fun_prop) (fun y => by positivity)
    (fun y => powerEnvelope hl hb (linForm a y))

def realVector (y : Fin N → ℝ) (i : Fin N) : ℂ := y i

theorem lawMoment (g : Bool) (hl : 2 ≤ l) (a : Fin N → ℂ) :
    MeanCap (vectorLaw N g) (fun y => ‖chaos realVector a y‖^l)
      ((4*√l)^l * (energy a)^(l/2)) := by
  have := realProb g
  have hl' : 0 < l := by linarith
  have H : 0 ≤ energy a := sum_nonneg fun i _ => sq_nonneg _
  rcases H.eq_or_lt with h|h
  · have e (i) : a i = 0 := by
      have e1 : ‖a i‖^2 ≤ energy a :=
        single_le_sum (f := fun j => ‖a j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (a i)])
    simp [MeanCap,chaos,e,energy,Real.zero_rpow hl'.ne',Real.zero_rpow (by positivity : l/2 ≠ 0)]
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
  have hu := realLawMoment g hl hb u (by
    rw [he,eq]; gcongr; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
  have hv := realLawMoment g hl hb v (by
    rw [he,eq]; gcongr; exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))
  have hp (e) : ‖chaos realVector a e‖^l ≤ (2:ℝ)^l * (|linForm u e|^l + |linForm v e|^l) := by
    have er : (chaos realVector a e).re = linForm u e := by
      unfold chaos realVector
      rw [show ∀ g : Fin N → ℂ, (∑ i, g i).re = ∑ i,(g i).re from
        fun g => map_sum Complex.reCLM g _]
      simp [linForm,u,mul_comm]
    have ei : (chaos realVector a e).im = linForm v e := by
      unfold chaos realVector
      rw [show ∀ g : Fin N → ℂ, (∑ i, g i).im = ∑ i,(g i).im from
        fun g => map_sum Complex.imCLM g _]
      simp [linForm,v,mul_comm]
    have hn := Complex.norm_le_abs_re_add_abs_im (chaos realVector a e)
    rw [er,ei] at hn
    rcases le_total |linForm u e| |linForm v e| with e1|e1
    · have ht := Real.rpow_le_rpow (norm_nonneg _) (by linarith :
        ‖chaos realVector a e‖ ≤ 2*|linForm v e|) hl'.le
      rw [Real.mul_rpow (by norm_num) (by positivity)] at ht
      exact ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
    have ht := Real.rpow_le_rpow (norm_nonneg _) (by linarith :
        ‖chaos realVector a e‖ ≤ 2*|linForm u e|) hl'.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  refine (((hu.plus hv).scale (by positivity : 0 ≤ (2:ℝ)^l)).down
    (by unfold chaos realVector; fun_prop) (fun _ => by positivity) hp).bound ?_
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
  linear_combination (2:ℝ)^l * (√l)^l * (energy a)^(l/2) * h4


end Perm86.P1
