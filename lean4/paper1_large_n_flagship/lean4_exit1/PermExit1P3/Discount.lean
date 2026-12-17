module

public import PermExit1P3.Scales

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real

theorem discountHalf (T : ℕ) {x D : ℝ} (hx : 0 < x) (hD : 0 ≤ D)
    (h : 2*T*D ≤ x) : 1/2 ≤ ((1+D/x)^T)⁻¹ := by
  have hp : 0 < 1+D/x := by positivity
  rw [one_div,inv_le_inv₀ (by norm_num) (by positivity),
    ← log_le_log_iff (by positivity) (by norm_num),log_pow]
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp)
    (Nat.cast_nonneg (α:=ℝ) T)
  have b : (T:ℝ)*(D/x) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hx]; linarith
  linarith [log_two_gt_d9]

theorem eventualDiscount (b opening : ℕ) (c : FixedCaps) :
    ∃ N : ℕ, ∀ n ≥ N, 1/2 ≤
      ((1+drift b c.d₃ c.d₅/(n:ℝ))^(opening+⌊(n:ℝ)^(17/20:ℝ)⌋₊))⁻¹ := by
  let D := drift b c.d₃ c.d₅
  have hD : 0 ≤ D := le_trans (by positivity) (driftBoth b c.d₃ c.d₅).2.2
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (20*(D+opening+4)))
  refine ⟨N,fun n hn => ?_⟩
  have a := hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn)
  have p : (0:ℝ) < n := (exp_pos _).trans a
  have l := Real.log_lt_log (exp_pos _) a
  rw [log_exp] at l
  have one : (1:ℝ) ≤ n := by linarith [log_le_sub_one_of_pos p,Nat.cast_nonneg (α:=ℝ) opening]
  have u : D+opening+4 ≤ (n:ℝ)^(1/20:ℝ) := by
    rw [rpow_def_of_pos p]
    linarith [Real.add_one_le_exp (log n*(1/20))]
  have d : D ≤ (n:ℝ)^(1/20:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) opening]
  have op : (opening:ℝ) ≤ (n:ℝ)^(17/20:ℝ) :=
    le_trans (by linarith : (opening:ℝ) ≤ (n:ℝ)^(1/20:ℝ))
      (rpow_le_rpow_of_exponent_le one (by norm_num))
  have k : (4:ℝ) ≤ (n:ℝ)^(1/10:ℝ) :=
    le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) opening] : (4:ℝ) ≤ (n:ℝ)^(1/20:ℝ))
      (rpow_le_rpow_of_exponent_le one (by norm_num))
  apply discountHalf _ p hD
  rw [Nat.cast_add]
  have t := Nat.floor_le (by positivity : (0:ℝ) ≤ (n:ℝ)^(17/20:ℝ))
  calc
    _ ≤ 2*((n:ℝ)^(17/20:ℝ)+(n:ℝ)^(17/20:ℝ))*(n:ℝ)^(1/20:ℝ) := by gcongr
    _ = 4*((n:ℝ)^(17/20:ℝ)*(n:ℝ)^(1/20:ℝ)) := by ring
    _ ≤ (n:ℝ)^(1/10:ℝ)*((n:ℝ)^(17/20:ℝ)*(n:ℝ)^(1/20:ℝ)) := by gcongr
    _ = _ := by rw [← rpow_add p,← rpow_add p,
      show (1:ℝ)/10+(17/20+1/20)=1 by norm_num,rpow_one]

end PermExit1P3
