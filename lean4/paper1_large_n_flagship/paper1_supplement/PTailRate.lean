import PermExit1P3.Pad

/-! The exponent in the strict tail estimate, including integer rounding. -/
noncomputable section
namespace Paper1.Tail
open PermExit1P3 Real

set_option exponentiation.threshold 1024 in
theorem slope_tail : (494:ℝ)/10 * log 2 < 2*slope 1000 - 1000*log 2 - slope 890 := by
  have aux (p a x y z t : ℕ) (h : 2^p*(y^2*2^a*z)^10 < (x^2*t)^10)
      (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t) :
      (p:ℝ)/10*log 2 < 2*(log x-log y)-a*log 2-(log z-log t) := by
    have e : (2:ℝ)^p*((y:ℝ)^2*2^a*z)^10 < ((x:ℝ)^2*t)^10 := by exact_mod_cast h
    have b := log_lt_log (by positivity) e
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at b
    push_cast at b
    linarith
  have e := aux 494 1000 (entropyNum 1000) (entropyDen 1000) (entropyNum 890) (entropyDen 890)
    entropyConstants.tail.1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [Nat.cast_ofNat,Nat.cast_ofNat] at e
  exact e

/-- The coefficient in (32), with an explicit logarithmic remainder. -/
theorem tail_rate {n : ℕ} (hn : 2 ≤ n) :
    (TailCoeff n (center n):ℝ) ≤ (2:ℝ)^(-(494:ℝ)/10000*n + 4000*log n) := by
  let k := n/1000
  let m := Nat.pred (n/2+cut n)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have a : layer (1000*k) (390*k) ≤ layer n (cut n) := by
    unfold k cut; apply padded <;> omega
  have c : layer m (cut n) ≤ layer (890*(k+1)) (390*(k+1)) := by
    unfold m k cut; rw [Nat.pred_eq_sub_one]; apply padded <;> omega
  have pa := Book.layerPos (by omega : 390*k ≤ 1000*k)
  have pm : 0 < layer m (cut n) := Book.layerPos (by unfold m; rw [Nat.pred_eq_sub_one]; omega)
  have pc := pa.trans_le a
  have lo := (blockLog 1000 k (by decide)).1.trans (log_le_log pa a)
  have up := (log_le_log pm c).trans (blockLog 890 (k+1) (by decide)).2
  push_cast at lo up
  have s : (1000:ℝ)*k ≤ n := by exact_mod_cast (by unfold k; omega : 1000*k ≤ n)
  have s' : (n:ℝ) ≤ 1000*k+1000 := by exact_mod_cast (by unfold k; omega : n ≤ 1000*k+1000)
  have ll : log 2 ≤ log n := log_le_log (by norm_num) hn'
  have l0 : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have l2 : 0 ≤ log 2 := by linarith
  have k₂ := mul_le_mul_of_nonneg_right s' l2
  have plus : log ((1000:ℝ)*k+1) ≤ log n + log 2 := by
    rw [← log_mul hp.ne' (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  have gap := mul_le_mul_of_nonneg_left slope_tail.le (Nat.cast_nonneg (α:=ℝ) k)
  have hi : slope 890 ≤ 900*log 2 := by linarith [slope_tail,slopeUpper]
  have ll2 := mul_le_mul_of_nonneg_right l0 (l2.trans ll)
  have g : (G n:ℝ) - center n ≤ 2^n := by
    apply (sub_le_self _ (by positivity)).trans
    unfold G
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n 1))
  have e : (TailCoeff n (center n):ℝ) =
      ((G n:ℝ)-center n) * layer m (cut n) / (layer n (cut n))^2 := by
    unfold TailCoeff layer m
    push_cast
    rfl
  rw [e]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right g pm.le) (sq_nonneg _)).trans
  rw [← Real.log_le_log_iff (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) pm.ne',log_pow,log_pow,Real.log_rpow (by norm_num)]
  push_cast
  linarith only [lo,up,plus,k₂,gap,hi,ll,ll2,l2]

theorem tail_rate_strict {n : ℕ} (h : Tall n) :
    (2:ℝ)^(-(494:ℝ)/10000*n + 4000*log n) < 1/2 := by
  rw [one_div,← Real.rpow_neg_one]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have large : (1000000000000:ℝ) ≤ n := by exact_mod_cast h.large
  linarith [h.strong.1,h.strong.2]

end Paper1.Tail
