module

public import PermExit1P2.DOutTrace

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Filter
open scoped Topology
variable {src : P2NumericInterface} {z : EndPlan src} {n : ℕ}

def combined (r : ReturnScale n z) (C : ℝ) :=
  readBill r + distortion r*unitCost z*siteBudget z +
    (1+distortion r)*(4*z.quadratic.trace*z.span.ζ+C*logProducts n+2*n*r.exception)/2

def finalPayment (r : ReturnScale n z) (C : ℝ) :=
  distortion r ≤ 1 ∧ combined r C ≤ z.quadratic.cost*√z.span.ζ

theorem residualPos (r : ReturnScale n z) : 0 ≤ r.residual := by
  have p : 0 < r.C_ret := lt_of_lt_of_le zero_lt_one r.positive.1
  have h : 0 < log n := by linarith [r.quad.sel.tree.raised.logHuge]
  unfold ReturnScale.residual ReturnScale.exception tailCap power
  positivity

theorem finishAlgebra (r : ReturnScale n z) (X : ℝ) (price : finalPayment r X)
    {S V U Y B A E F : ℝ} (hs : S ≤ siteBudget z)
    (gain : Y + 2/(n:ℝ)*(z.base.caps.bias+A-readBill r) ≤ V)
    (loss : B ≤ (2/n:ℝ)*unitCost z*S+r.residual/n)
    (trace : n*E ≤ 4*z.quadratic.trace*z.span.ζ+X*logProducts n)
    (tail : F ≤ r.exception)
    (lower : V-(1+distortion r)*(B+E+2*F) ≤ U) :
    2/(n:ℝ)*(z.base.caps.bias+A-unitCost z*S-z.quadratic.cost*√z.span.ζ-r.residual) ≤ U-Y := by
  have hn : (0:ℝ) < n := by
    exact_mod_cast (show 0<n by have := r.quad.sel.tree.raised.head.1;omega)
  have d : 0 ≤ distortion r := by unfold distortion;positivity
  have w : 0 ≤ 1+distortion r := by positivity
  have cap := price.2
  unfold combined at cap
  have a := mul_le_mul_of_nonneg_left hs (mul_nonneg d (by unfold unitCost;positivity : 0 ≤ unitCost z))
  have b := mul_le_mul_of_nonneg_right price.1 (residualPos r)
  apply le_of_mul_le_mul_left _ hn
  have g := mul_le_mul_of_nonneg_left gain hn.le
  have l := mul_le_mul_of_nonneg_left lower hn.le
  have f := mul_le_mul_of_nonneg_left loss hn.le
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hn.ne'] at g
  rw [mul_add,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne'] at f
  rw [← mul_assoc,mul_div_cancel₀ _ hn.ne']
  linarith only [g,l,a,b,cap,mul_le_mul_of_nonneg_left f w,
    mul_le_mul_of_nonneg_left trace w,mul_le_mul_of_nonneg_left tail (mul_nonneg hn.le w)]
