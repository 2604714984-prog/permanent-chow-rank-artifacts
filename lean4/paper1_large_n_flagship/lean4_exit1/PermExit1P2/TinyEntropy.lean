module

public import PermExit1P2.TinyImage

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] [CharZero K] {n s j : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n} {A : LocalInput I L n2} {B : StrictMax A}

namespace Tiny

theorem shadowLoss (t : TinyScale n) (w : prefixRoom n 3 sam)
    {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z) (u : z ≤ 4*x*(n:ℝ)^(-98:ℤ)) :
    n*(z+2*factor/(2*factor+1)*(224/(sam^2*n)*z)) ≤ x := by
  have k : (3:ℝ) ≤ n := by exact_mod_cast t.subboard.1
  have pn : 0 < (n:ℝ) := by linarith
  have a := rate.1
  have d : 0 < factor := div_pos (by norm_num) a
  have r : 2*factor/(2*factor+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have p := sizeBound w
  have q : 224/sam^2 ≤ (n:ℝ)^2 := (div_le_iff₀ (by positivity)).mpr (by
    linarith only [show (32:ℝ)^2 ≤ (sam*n)^2 from pow_le_pow_left₀ (by norm_num) p 2])
  have h : 8*(n:ℝ)^2 ≤ (n:ℝ)^98 := by
    have g := pow_le_pow_right₀ (show (1:ℝ) ≤ n by linarith) (show 4 ≤ 98 by decide)
    have b := mul_le_mul_of_nonneg_right (show 8 ≤ (n:ℝ)^2 by nlinarith) (sq_nonneg (n:ℝ))
    linarith only [g,b]
  have y : 2*(n:ℝ)^2*z ≤ x := by
    apply le_trans (mul_le_mul_of_nonneg_left u (by positivity))
    rw [zpow_neg,zpow_ofNat,← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h hx.le]
  have temp := mul_le_of_le_one_left (by positivity : 0 ≤ 224/(sam^2*n)*z) r
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl temp) pn.le).trans
  rw [mul_add,← mul_assoc,show (n:ℝ)*(224/(sam^2*n))=224/sam^2 by field_simp]
  linarith only [y,mul_le_mul_of_nonneg_right q hz,
    mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith) hz]

theorem entropyBound (t : TinyScale n) (w : prefixRoom n 3 sam) {x z y : ℝ}
    (hx : 0 < x) (hz : 0 ≤ z) (u : z ≤ 4*x*(n:ℝ)^(-98:ℤ))
    (gap : y-x ≤ t.constants.ratio/√n*x+z)
    (entropy : x*log (1/x)/(2*n*(2*factor+1)) - (2*factor/(2*factor+1))*(224/(sam^2*n)*z) ≤ y-x) :
    entropyRate*log (1/x) ≤ t.constants.ratio*√n+1 := by
  have k : (3:ℝ) ≤ n := by exact_mod_cast t.subboard.1
  have pn : 0 < (n:ℝ) := by linarith
  have a : 0 < factor := div_pos (by norm_num) rate.1
  have e : n*(x*log (1/x)/(2*n*(2*factor+1)))=entropyRate*log (1/x)*x := by
    unfold entropyRate
    field_simp
  have q : (n:ℝ)*(t.constants.ratio/√n*x) = t.constants.ratio*√n*x := by
    field_simp
    rw [Real.sq_sqrt pn.le,mul_comm]
  apply le_of_mul_le_mul_right _ hx
  linarith only [e,q,shadowLoss t w hx hz u,mul_le_mul_of_nonneg_left (entropy.trans gap) pn.le]

