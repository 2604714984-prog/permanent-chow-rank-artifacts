module

public import PermExit1P1.RealGroups

@[expose] public section

open Finset Matrix Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace Perm86.P1

theorem gaussianSquare {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, exp (s/(2*(1+s))*x^2) ∂gaussianReal 0 1) = √(1+s) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  simp only [gaussianPDFReal, NNReal.coe_one,mul_one,sub_zero,smul_eq_mul,
    mul_assoc,← Real.exp_add]
  have eq (x : ℝ) : -x^2/2 + s/(2*(1+s))*x^2 = -(1/(2*(1+s)))*x^2 := by
    field_simp
    ring
  simp_rw [eq]
  rw [integral_const_mul,integral_gaussian,show π/(1/(2*(1+s))) = 2*π*(1+s) by field_simp,
    Real.sqrt_mul (by positivity : 0 ≤ 2*π)]
  field_simp

theorem squareMGF {s : ℝ} (hs : 0 ≤ s) :
    ∀ g : Bool, 0 < (∫ x, exp (s/(2*(1+s))*x^2) ∂realLaw g) ∧
      (∫ x, exp (s/(2*(1+s))*x^2) ∂realLaw g) ≤ exp (s/2) := by
  intro g
  cases g
  · simp only [realLaw,Bool.false_eq_true,↓reduceIte,integral_bernoulliMeasure,
      smul_eq_mul,neg_sq,one_pow,mul_one]
    have h : s/(2*(1+s)) ≤ s/2 := by field_simp; nlinarith
    constructor
    · positivity
    linarith [Real.exp_le_exp.mpr h]
  simp only [realLaw,↓reduceIte,gaussianSquare hs]
  refine ⟨by positivity, (Real.sqrt_le_iff).mpr ⟨(exp_pos _).le,?_⟩⟩
  rw [sq, ← exp_add, add_halves]
  linarith [add_one_le_exp s]

variable {N : ℕ} {l : ℝ}

def squares (x : Fin N → ℝ) := ∑ i, x i ^ 2

theorem lengthMGF (g : Bool) (hn : 0 < N) (hl : 2 ≤ l) :
    MeanCap (vectorLaw N g) (fun y => exp (l/(2*(N+l))*squares y)) (exp (l/2)) := by
  have := realProb g
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hl' : 0 < l := by linarith
  let s := l/N
  have hs : 0 ≤ s := by unfold s; positivity
  have e : (∫ y, exp (l/(2*(N+l))*squares y) ∂vectorLaw N g) =
      ∏ _i : Fin N, ∫ z, exp (s/(2*(1+s))*z^2) ∂realLaw g := by
    rw [show l/(2*(N+l)) = s/(2*(1+s)) by unfold s; field_simp]
    simp only [squares,Finset.mul_sum,exp_sum]
    exact integral_fintype_prod_eq_prod (fun _ z => exp (s/(2*(1+s))*z^2))
  constructor
  · by_contra h
    rw [integral_undef h] at e
    exact (prod_pos (s := (univ : Finset (Fin N))) fun _ _ => (squareMGF hs g).1).ne e
  rw [e]
  refine le_trans (prod_le_prod₀ (fun _ _ => (squareMGF hs g).1.le)
    (fun _ _ => (squareMGF hs g).2)) ?_
  rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,
    show N*(s/2) = l/2 by unfold s; field_simp]

theorem lengthCap (g : Bool) (hn : 0 < N) (hl : 2 ≤ l) :
    MeanCap (vectorLaw N g) (fun y => (squares y)^(l/2)) (((N:ℝ)+l)^(l/2)) := by
  have hl' : 0 < l := by linarith
  let B := (N:ℝ)+l
  have hb : 0 < B := by unfold B; positivity
  have h := (lengthMGF g hn hl).scale
    (by positivity : 0 ≤ B^(l/2)*exp (-(l/2)))
  rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one] at h
  refine h.down (by unfold squares; fun_prop) (fun y =>
    rpow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _) ?_
  intro y
  have he : squares y/B ≤ exp (squares y/B-1) := by
    simpa using add_one_le_exp (squares y/B-1)
  have hs : 0 ≤ squares y := sum_nonneg fun _ _ => sq_nonneg _
  have hh := rpow_le_rpow (by positivity) he (by positivity : 0 ≤ l/2)
  rw [Real.div_rpow hs hb.le,← Real.exp_mul,div_le_iff₀ (by positivity)] at hh
  rw [mul_assoc,← exp_add,show -(l/2)+l/(2*(N+l))*squares y =
    (squares y/B-1)*(l/2) by unfold B;field_simp;ring,mul_comm]
  exact hh

end Perm86.P1
