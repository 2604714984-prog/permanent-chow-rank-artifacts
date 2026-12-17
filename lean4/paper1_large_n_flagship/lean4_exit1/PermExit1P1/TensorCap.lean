module

public import PermExit1P1.LawMoment

@[expose] public section

open Finset Matrix Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace Perm86.P1

variable {I J Ω Γ : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} {ν : Measure Γ} {p l C D : ℝ}

theorem capMinkowski (hp : 1 ≤ p) (_hc : 0 ≤ C)
    (f : I → Ω → ℝ) (hf : ∀ i w, 0 ≤ f i w) (hm : ∀ i, Measurable (f i))
    (g : I → ℝ) (hg : ∀ i, 0 ≤ g i) (hz : ∀ i, g i = 0 → ∀ w, f i w = 0)
    (hb : ∀ i, MeanCap μ (fun w => (f i w)^p) (C*(g i)^p)) :
    MeanCap μ (fun w => (∑ i, f i w)^p) (C*(∑ i,g i)^p) := by
  let B := ∑ i, g i
  have hp' : 0 < p := by linarith
  have hB : 0 ≤ B := sum_nonneg fun i _ => hg i
  rcases hB.eq_or_lt with h|h
  · have h0 (i) : g i = 0 := le_antisymm
      ((single_le_sum (f := g) (fun j _ => hg j) (mem_univ i)).trans h.ge) (hg i)
    simp [MeanCap,h0,fun i => hz i (h0 i), Real.zero_rpow hp'.ne']
  let w (i) := g i/B
  have hw (i) : 0 ≤ w i := div_nonneg (hg i) h.le
  have hw' : ∑ i, w i = 1 := by unfold w; rw [← sum_div,div_self h.ne']
  have hi (i) : MeanCap μ (fun y => w i * (f i y/g i)^p) (w i*C) := by
    have h1 := hg i
    have hh := ((hb i).scale (by positivity : 0 ≤ ((g i)^p)⁻¹)).scale (hw i)
    simp only [Real.div_rpow (hf i _) h1]
    simp only [div_eq_inv_mul]
    refine hh.bound ?_
    rcases h1.eq_or_lt with he|he
    · simp [w,← he]
    exact le_of_eq (by field_simp)
  have ha := (capSum hi).scale (by positivity : 0 ≤ B^p)
  rw [← sum_mul,hw',one_mul,mul_comm (B^p)] at ha
  refine ha.down (by fun_prop) (fun y => rpow_nonneg (sum_nonneg fun _ _ => hf ..) _) ?_
  intro y
  have hj := (convexOn_rpow hp).map_sum_le (fun i _ => hw i) hw'
    (p := fun i => f i y / g i) (fun i _ => div_nonneg (hf i y) (hg i))
  simp only [smul_eq_mul] at hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (by positivity))
  rw [← Real.mul_rpow h.le (sum_nonneg fun i _ => mul_nonneg (hw i)
    (div_nonneg (hf i y) (hg i))),Finset.mul_sum]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold w
  by_cases he : g i = 0
  · simp [hz i he]
  field_simp

def LawCap (μ : Measure Ω) (l C : ℝ) (X : Ω → I → ℂ) :=
  ∀ a, MeanCap μ (fun y => ‖chaos X a y‖^l) (C*(energy a)^(l/2))

theorem capBilinear [SFinite μ] [SFinite ν] (hl : 2 ≤ l) (hc : 0 ≤ C) (hd : 0 ≤ D)
    {X : Ω → I → ℂ} {Y : Γ → J → ℂ} (mx : Measurable X) (my : Measurable Y)
    (hx : LawCap μ l C X) (hy : LawCap ν l D Y) (a : I → J → ℂ) :
    MeanCap (μ.prod ν) (fun z => ‖∑ i, X z.1 i * chaos Y (a i) z.2‖^l)
      (C*D*(∑ i, energy (a i))^(l/2)) := by
  have hz (i) (h : energy (a i) = 0) (y : Γ) : ‖chaos Y (a i) y‖^2 = 0 := by
    have he (j) : a i j = 0 := by
      have h1 : ‖a i j‖^2 ≤ energy (a i) :=
        single_le_sum (f := fun j => ‖a i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (a i j)])
    simp [chaos,he]
  have ht := capMinkowski (show 1 ≤ l/2 by linarith) hd
    (fun i y => ‖chaos Y (a i) y‖^2) (fun _ _ => sq_nonneg _)
    (fun _ => by unfold chaos; fun_prop) (fun i => energy (a i))
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hz (μ := ν) (by
      intro i
      simp only [← Real.rpow_natCast_mul (norm_nonneg _),Nat.cast_ofNat,
        mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact hy _)
  rw [mul_assoc]
  exact capProduct (by unfold chaos; fun_prop) (fun _ => by positivity)
    (fun y => hx (fun i => chaos Y (a i) y)) (ht.scale hc)

end Perm86.P1
