module

public import PermExit1P2.DModelFee

@[expose] public section
noncomputable section
namespace Perm86.P2.Bill
open Real
variable {n N j l : ℕ} {M : ℝ}

theorem shift (hn : 1 ≤ n) (hN : (n:ℝ)/2 ≤ N)
    (hj : |(j:ℝ)-N/2| ≤ 16*power n 3 4) :
    (|(j:ℝ)-N/2|+1)/N ≤ 34 / power n 1 4 := by
  have nx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  have q : (0:ℝ) < N := by linarith
  have a : 1 ≤ power n 3 4 := Real.one_le_rpow nx (by norm_num)
  have b : power n 3 4*power n 1 4=n := by
    unfold power
    rw [← Real.rpow_add p];norm_num
  apply (div_le_div_iff₀ q (by unfold power;positivity)).mpr
  refine (mul_le_mul_of_nonneg_right (show |(j:ℝ)-N/2|+1 ≤ 17*power n 3 4 by linarith)
    (by unfold power;positivity : 0 ≤ power n 1 4)).trans ?_
  rw [mul_assoc,b]
  linarith

theorem smallRoot (hn : 1 ≤ n) (hN : (n:ℝ)/2 ≤ N) (h : (l:ℝ) ≤ power n 1 4) :
    √((l:ℝ)/N) ≤ 2/power n 1 4 ∧ √l ≤ power n 1 8 := by
  have nx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  have q : (0:ℝ) < N := by linarith
  have z : 0 < power n 1 4 := by unfold power;positivity
  have a : power n 1 4*(power n 1 4)^2 ≤ n := by
    unfold power
    rw [← Real.rpow_mul_natCast p.le,← Real.rpow_add p]
    exact (Real.rpow_le_rpow_of_exponent_le nx
      (show (1:ℝ)/4+1/4*(2:ℕ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  constructor
  · rw [Real.sqrt_le_left (by positivity),div_pow,div_le_div_iff₀ q (by positivity)]
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (a.trans (by linarith))
  rw [Real.sqrt_le_left (by unfold power;positivity),power,← Real.rpow_mul_natCast p.le]
  convert h using 1
  unfold power;norm_num

theorem largeRoot (hn : 1 ≤ n) (hN : (n:ℝ)/2 ≤ N) (hm : 0 < M) (hl : 1 ≤ log n)
    (h : (l:ℝ) ≤ M*√n*log n) :
    √((l:ℝ)/N) ≤ (M+2)*√(log n)/power n 1 4 ∧ √l/√(√N) ≤ (M+2)*√(log n) := by
  have nx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  have q : (0:ℝ) < N := by linarith
  have z : 0 < power n 1 4 := by unfold power;positivity
  have t : 0 < log n := by linarith
  have a : 2*M ≤ (M+2)^2 := by nlinarith
  have b : √n ≤ 2*√N := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt q.le]
    linarith
  have r : (power n 1 4)^2=√n := by
    rw [power,← Real.rpow_mul_natCast p.le,Real.sqrt_eq_rpow];norm_num
  constructor
  · rw [Real.sqrt_le_left (by positivity),div_pow,div_le_div_iff₀ q (by positivity),r,
      mul_pow,Real.sq_sqrt t.le]
    calc
      _ ≤ M*√n*log n*√n := mul_le_mul_of_nonneg_right h (by positivity)
      _ = M*log n*n := by rw [show M*√n*log n*√n=M*log n*(√n)^2 by ring,Real.sq_sqrt p.le]
      _ ≤ M*log n*(2*N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2*M*log n*N := by ring
      _ ≤ _ := by gcongr
  rw [div_le_iff₀ (by positivity),Real.sqrt_le_left (by positivity),mul_pow,mul_pow,
    Real.sq_sqrt t.le,Real.sq_sqrt (Real.sqrt_nonneg _)]
  calc
    _ ≤ M*(2*√N)*log n := h.trans (by gcongr)
    _ = 2*M*log n*√N := by ring
    _ ≤ _ := by gcongr

end Perm86.P2.Bill
