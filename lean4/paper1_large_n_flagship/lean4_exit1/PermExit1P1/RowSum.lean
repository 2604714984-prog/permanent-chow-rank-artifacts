module

public import PermExit1P1.RowOperator

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N m : ℕ} {l : ℝ}

theorem costFourth (N m : ℕ) (l : ℝ) (hm : 0 < m) :
    rowCost N m l ^ 4 ≤ (4*exp 1)^4 * 4 *
      (2*l^2/(m:ℝ)^2 + 32*√((N:ℝ)/m)) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  let p := rankPower N m l
  have hr : (√p)^4 ≤ p^2 := by
    rcases le_total p 0 with h|h
    · rw [sqrt_eq_zero_of_nonpos h];simp [sq_nonneg]
    rw [show 4 = 2*2 from rfl,pow_mul,sq_sqrt h]
  have he : (√(2*(m:ℝ)))^4 = (2*(m:ℝ))^2 := by
    rw [show 4 = 2*2 from rfl,pow_mul,sq_sqrt (by positivity)]
  have hx : p^2 ≤ 2*l^2 + 32*(m:ℝ)^2*√((N:ℝ)/m) := by
    unfold p rankPower
    have h := sq_nonneg (l-4*m*√(√((N:ℝ)/m)))
    linear_combination h + 32*(m:ℝ)^2 * (Real.sq_sqrt
      (by positivity : 0 ≤ √((N:ℝ)/m)))
  change (exp 1 * (4*√p) * √(2*(m:ℝ)) / (m:ℝ))^4 ≤ _
  rw [div_pow,mul_pow,he,mul_pow,mul_pow]
  calc
    _ ≤ exp 1 ^ 4 * (4^4 * (2*l^2 + 32*(m:ℝ)^2*√((N:ℝ)/m))) *
        (2*(m:ℝ))^2 / (m:ℝ)^4 := by
      have hh := hr.trans hx
      gcongr
    _ = _ := by field_simp;ring

theorem costSum (N n : ℕ) (l : ℝ) :
    ∑ j ∈ range n, rowCost N (j+1) l ^ 4 ≤
      (4*exp 1)^4 * 4 * (4*l^2*(1-1/((n:ℝ)+1)) + 64*√N*√n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    refine (add_le_add ih (costFourth N (n+1) l (by omega))).trans ?_
    rw [← mul_add,Nat.cast_succ,Real.sqrt_div (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ha : 2*l^2/((n:ℝ)+1)^2 ≤
        4*l^2*(1-1/((n:ℝ)+1+1))-4*l^2*(1-1/((n:ℝ)+1)) := by
      field_simp
      nlinarith [mul_nonneg (sq_nonneg l) (Nat.cast_nonneg (α := ℝ) n)]
    have hb : 32*(√(N:ℝ)/√((n:ℝ)+1)) ≤
        64*√(N:ℝ)*√((n:ℝ)+1)-64*√(N:ℝ)*√(n:ℝ) := by
      have h : 1 ≤ 2*(√((n:ℝ)+1)-√(n:ℝ))*√((n:ℝ)+1) := by
        nlinarith [sq_nonneg (√((n:ℝ)+1)-√(n:ℝ)),
          sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1), sq_sqrt (Nat.cast_nonneg n)]
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 32*√(N:ℝ))]
    linarith only [ha,hb]

end Perm86.P1
