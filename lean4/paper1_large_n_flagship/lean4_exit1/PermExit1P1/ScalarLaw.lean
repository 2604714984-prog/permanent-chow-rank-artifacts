module

public import PermExit1P1.SliceMoment
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Bernoulli

@[expose] public section

open Finset Matrix Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace Perm86.P1

def realLaw (g : Bool) : Measure ℝ :=
  if g then gaussianReal 0 1 else bernoulliMeasure 1 (-1) ⟨1/2,by constructor <;> norm_num⟩

theorem realProb (g : Bool) : IsProbabilityMeasure (realLaw g) := by
  cases g <;> simp only [realLaw, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem scalarMGF (g : Bool) (t : ℝ) :
    0 < ∫ y, exp (t*y) ∂realLaw g ∧ (∫ y, exp (t*y) ∂realLaw g) ≤ exp (t^2/2) := by
  cases g
  · simp only [realLaw, Bool.false_eq_true, ↓reduceIte, integral_bernoulliMeasure,
      smul_eq_mul,mul_one,mul_neg]
    exact ⟨by positivity,by have h := cosh_le_exp_half_sq t; rw [Real.cosh_eq] at h; linarith⟩
  · have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
    simp only [mgf,NNReal.coe_one,one_mul,zero_mul,zero_add] at h
    simp only [realLaw, ↓reduceIte,h,le_refl,and_true,exp_pos]

abbrev vectorLaw (N : ℕ) (g : Bool) := Measure.pi (fun _ : Fin N => realLaw g)

def linForm {N : ℕ} (a y : Fin N → ℝ) := ∑ i, a i*y i

theorem vectorMGF {N : ℕ} (g : Bool) (a : Fin N → ℝ) (t : ℝ) :
    Integrable (fun y => exp (t*linForm a y)) (vectorLaw N g) ∧
    (∫ y, exp (t*linForm a y) ∂vectorLaw N g) ≤ exp (t^2*(∑ i,(a i)^2)/2) := by
  have := realProb g
  have e : (∫ y, exp (t*linForm a y) ∂vectorLaw N g) =
      ∏ i, ∫ z, exp (t*a i*z) ∂realLaw g := by
    simp only [linForm,Finset.mul_sum,exp_sum,← mul_assoc]
    exact integral_fintype_prod_eq_prod (fun i z => exp (t*a i*z))
  constructor
  · by_contra h
    rw [integral_undef h] at e
    exact (prod_pos (s := univ) fun i _ => (scalarMGF g (t*a i)).1).ne e
  have eq : t^2*(∑ i,(a i)^2)/2 = ∑ i,(t*a i)^2/2 := by
    simp only [mul_pow,div_eq_mul_inv,← Finset.mul_sum,← Finset.sum_mul]
  rw [eq,exp_sum,e]
  exact prod_le_prod₀ (fun i _ => (scalarMGF g _).1.le) (fun i _ => (scalarMGF g _).2)

end Perm86.P1
