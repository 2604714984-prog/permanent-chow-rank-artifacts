module

public import PermExit1P2.DModelWindow

@[expose] public section
noncomputable section
namespace Perm86.P2.Bill
open Real
variable {n N j l : ℕ} {M v τ y : ℝ}

theorem base (hn : 1 ≤ n) (hN : (n:ℝ)/2 ≤ N)
    (hv : 0 ≤ v) (ht : 0 ≤ τ) (hy : 0 < y) (l : ℕ) :
    v/N ≤ 2 * fee n l y v τ := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  have q : (0:ℝ) < N := by linarith
  have k := Real.log_nonneg a
  have z : 1/(n:ℝ) ≤ costV n l := by
    unfold costV power
    split
    · exact le_rfl
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right z (show 0 ≤ v+y by positivity))
    (mul_nonneg (nonneg hn l).2 ht)) (by norm_num : (0:ℝ) ≤ 2))
  rw [add_zero,div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ q p]
  nlinarith only [mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ 2*N by linarith) hv,mul_nonneg hy.le q.le]

theorem square (hn : 1 ≤ n) (hN : (n:ℝ)/2 ≤ N) (l : ℕ) :
    √((l:ℝ)/N)^2 ≤ 2*((l:ℝ)/n) := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have q : (0:ℝ) < N := by linarith
  rw [Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_div_iff₀ q p]
  nlinarith only [mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α:=ℝ) l)]

theorem smallFee (hn : 1 ≤ n) (h : (l:ℝ) ≤ power n 1 4)
    (hv : 0 ≤ v) (ht : 0 ≤ τ) (hy : 0 < y) :
    1/power n 1 4*((l:ℝ)/n)*(v+y) ≤ fee n l y v τ ∧
    1/power n 1 4*√l*(τ+y/(n:ℝ)^3) ≤ fee n l y v τ := by
  have nx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pn : (0:ℝ) < n := by linarith
  have p : 0 < power n 1 4 := by unfold power;positivity
  have q : 0 < power n 1 20 := by unfold power;positivity
  have z : 0 < power n (-3) 40 := by unfold power;positivity
  rw [fee,costV,costT,ite_eq_left h,ite_eq_left h]
  constructor
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ 1/power n 1 4*(power n 1 4/n)*(v+y) := by gcongr
      _ = _ := by field_simp
  have e : 1/power n 1 4*√l ≤ power n (-3) 40 / power n 1 20 := by
    refine (mul_le_mul_of_nonneg_left (smallRoot hn (show (n:ℝ)/2 ≤ n by linarith) h).2
      (by positivity : 0 ≤ 1/power n 1 4)).trans_eq ?_
    rw [div_mul_eq_mul_div,one_mul,div_eq_div_iff p.ne' q.ne']
    unfold power
    rw [← Real.rpow_add pn,← Real.rpow_add pn];norm_num
  have r : power n (-3) 40 / power n 1 20 ≤ 1 :=
    (div_le_one q).mpr (Real.rpow_le_rpow_of_exponent_le nx (by norm_num))
  have d : y/(n:ℝ)^3 ≤ 1/(n:ℝ)*(v+y) := by
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_div_of_nonneg_left hy.le pn (le_self_pow₀ nx (by norm_num : (3:ℕ) ≠ 0))).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hv) pn.le)
  rw [mul_add,add_comm]
  exact add_le_add ((mul_le_mul_of_nonneg_right (e.trans r) (by positivity :
    0 ≤ y/(n:ℝ)^3)).trans (by rwa [one_mul])) (mul_le_mul_of_nonneg_right e ht)

theorem largeFee (hn : 1 ≤ n) (h : ¬(l:ℝ) ≤ power n 1 4) (hlog : 1 ≤ log n)
    (hv : 0 ≤ v) (ht : 0 ≤ τ) (hy : 0 < y) :
    √(log n)/power n 1 4*((l:ℝ)/n)*(v+y) ≤ fee n l y v τ ∧
    √(log n)/power n 1 4*√(log n)*power n 9 40*
      (τ/power n 1 20+(v+y)/power n 3 4) ≤ fee n l y v τ := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have p : 0 < power n 1 4 := by unfold power;positivity
  have t : 0 < log n := by linarith
  have a : √(log n)/power n 1 4 ≤ power n (-1) 4*log n := by
    rw [power,power,neg_div,Real.rpow_neg pn.le,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_left t.le |>.mpr
      (by nlinarith)) (by positivity)
  have b : √(log n)/power n 1 4*√(log n)*power n 9 40 = power n (-1) 40*log n := by
    rw [div_mul_eq_mul_div,← sq,Real.sq_sqrt t.le,div_eq_mul_inv,mul_assoc,power,power,power,
      ← Real.rpow_neg pn.le,← Real.rpow_add pn]
    norm_num
    ring
  rw [fee,costV,costT,ite_eq_right h,ite_eq_right h,b]
  constructor
  · apply le_trans _ (le_add_of_nonneg_right (by unfold power;positivity))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (l:ℝ)/n)).trans
      (le_add_of_nonneg_left (by unfold power;positivity))
  rw [mul_add,add_comm,← mul_div_assoc,← mul_div_assoc,mul_comm (power n (-1) 40*log n) (v+y)]
  have he : ∀ x t v : ℝ, v*x/t = x/t*v := by intros;ring
  rw [he _ _ (v+y), mul_comm (power n (-1) 40*log n) τ, he _ _ τ]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (le_add_of_nonneg_left (by positivity)).trans
    (le_add_of_nonneg_right (by unfold power;positivity))

end Perm86.P2.Bill
