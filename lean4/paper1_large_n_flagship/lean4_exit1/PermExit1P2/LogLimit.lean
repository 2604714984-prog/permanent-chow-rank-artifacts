module

public import PermExit1P2.UniformLeaves

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter
open scoped Topology

def logProducts (n : ℕ) :=
  (log n)^2/(n:ℝ)+(power n (-1) 4+√(log n/n))*log n+
    power n 3 4*√(log n)*(power n (-4) 5+(n:ℝ)^(-3:ℤ))

theorem logMonomial (r s : ℝ) (h : 0 < s) :
    Tendsto (fun n : ℕ => (log n)^r*(n:ℝ)^(-s)) atTop (𝓝 0) := by
  have f := (isLittleO_log_rpow_rpow_atTop r h).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply f.congr'
  filter_upwards with n
  simp only [Function.comp_apply,Real.rpow_neg (Nat.cast_nonneg (α:=ℝ) n),div_eq_mul_inv]

theorem logProductsLimit : Tendsto logProducts atTop (𝓝 0) := by
  have a := logMonomial 2 1 (by norm_num)
  have b := logMonomial 1 (1/4) (by norm_num)
  have c := logMonomial (3/2) (1/2) (by norm_num)
  have d := logMonomial (1/2) (1/20) (by norm_num)
  have f := logMonomial (1/2) (9/4) (by norm_num)
  have g := (a.add (b.add c)).add (d.add f)
  simp only [add_zero] at g
  apply g.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have p : (0:ℝ)<n := by linarith
  have q := Real.log_pos h
  have e₁ : power n 3 4 * power n (-4) 5 = (n:ℝ)^(-(1/20:ℝ)) := by
    rw [power,power,← Real.rpow_add p];norm_num
  have e₂ : power n 3 4*(n:ℝ)^(-3:ℤ) = (n:ℝ)^(-(9/4:ℝ)) := by
    rw [power,← Real.rpow_intCast,← Real.rpow_add p];norm_num
  have e₃ : (log n)^((3:ℝ)/2) = √(log n)*log n := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add_one q.ne'];norm_num
  have e₄ : (n:ℝ)^(-(1/2:ℝ)) = (√(n:ℝ))⁻¹ := by
    rw [Real.rpow_neg p.le,Real.sqrt_eq_rpow]
  rw [logProducts,Real.sqrt_div q.le,Real.rpow_two,Real.rpow_one,Real.rpow_neg_one,
    e₃,e₄,← Real.sqrt_eq_rpow,← e₁,← e₂]
  unfold power
  norm_num
  ring

