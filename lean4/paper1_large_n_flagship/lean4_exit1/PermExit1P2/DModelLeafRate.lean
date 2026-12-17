module

public import PermExit1P2.DModelBill
public import PermExit1P2.MomOrder
public import PermExit1P1.TraceBounds

@[expose] public section
noncomputable section
namespace Perm86.P2.Bill
open Real Filter
variable {n m j l : ℕ} {C v τ : ℝ}

theorem ordinary :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 ≤ log n ∧ 4 < coarseOrder n ∧ log n ≤ coarseOrder n ∧
      (coarseOrder n:ℝ) ≤ 4*log n ∧ (coarseOrder n:ℝ) ≤ power n 1 4 := by
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1),coarseReady,High.logRoom 4 0 (by norm_num : (0:ℝ) < 1/4)]
    with n hn t c g
  change 1 ≤ log n at t
  change 4*log n+0 ≤ power n 1 4 at g
  have b := Nat.le_ceil (log n)
  have a := Nat.ceil_lt_add_one (show 0 ≤ log n by linarith)
  refine ⟨hn,t,c.1,?_⟩
  unfold coarseOrder
  push_cast
  exact ⟨by linarith,by linarith,by linarith⟩

theorem envelope (hn : 1 ≤ n) (t : 1 ≤ log n) :
    power n (-1) 4 * log n / n ≤ logProducts n/n ∧
    (log n/n)^2 ≤ logProducts n/n ∧
    power n (-1) 4 * √(log n) * (1/(n:ℝ)^3) ≤ logProducts n/n := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h : (0:ℝ) < n := by linarith
  have p : 0 ≤ log n := by linarith
  have q : power n (-1) 4 * log n / n ≤ logProducts n/n := by
    apply div_le_div_of_nonneg_right _ h.le
    unfold logProducts
    exact ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) p).trans
      (le_add_of_nonneg_left (div_nonneg (sq_nonneg (log n)) h.le))).trans
        (le_add_of_nonneg_right (by unfold power;positivity))
  refine ⟨q,?_,?_⟩
  · rw [div_pow,sq (n:ℝ),← div_div]
    apply div_le_div_of_nonneg_right _ h.le
    unfold logProducts
    exact (le_add_of_nonneg_right (by unfold power;positivity)).trans
      (le_add_of_nonneg_right (by unfold power;positivity))
  apply le_trans _ q
  rw [div_eq_mul_one_div (power n (-1) 4 * log n)]
  have b : √(log n) ≤ log n := (Real.sqrt_le_left p).mpr (by nlinarith)
  have r : (n:ℝ) ≤ (n:ℝ)^3 := le_self_pow₀ a (by norm_num)
  have z : 0 ≤ power n (-1) 4 := by unfold power;positivity
  gcongr

theorem leafScale (hn : 1 ≤ n) (t : 1 ≤ log n) (hm : (n:ℝ)/2 ≤ m)
    (hj : |(j:ℝ)-m/2| ≤ 16*power n 3 4)
    (hl : (l:ℝ) ≤ 4*log n) (hs : (l:ℝ) ≤ power n 1 4) :
    P1.alpha m j l ≤ 36*power n (-1) 4 ∧
      P1.beta m l ^ 2 ≤ 8*(log n/n) ∧ √l ≤ 2*√(log n) ∧
      ((l:ℝ)/m)^2 ≤ 64*(logProducts n/n) := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have q : (0:ℝ) < m := by linarith
  have r : 0 < log n := by linarith
  have a : (l:ℝ)/m ≤ 8*(log n/n) := by
    rw [← mul_div_assoc,div_le_div_iff₀ q p]
    linarith only [mul_le_mul_of_nonneg_right hl p.le,mul_le_mul_of_nonneg_right hm r.le]
  refine ⟨?_,?_,?_,?_⟩
  · apply (add_le_add (shift hn hm hj) (smallRoot hn hm hs).1).trans_eq
    rw [← add_div,power,power,neg_div,Real.rpow_neg p.le,div_eq_mul_inv]
    norm_num
  · rwa [P1.beta,Real.sq_sqrt (by positivity : (0:ℝ) ≤ (l:ℝ)/m)]
  · rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt r.le]
    linarith
  apply (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (l:ℝ)/m) a 2).trans
  rw [mul_pow,show (8:ℝ)^2=64 by norm_num]
  exact mul_le_mul_of_nonneg_left (envelope hn t).2.1 (by norm_num)

end Perm86.P2.Bill
