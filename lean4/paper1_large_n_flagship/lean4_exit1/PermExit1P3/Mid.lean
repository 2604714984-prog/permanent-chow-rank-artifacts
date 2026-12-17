module

public import PermExit1P3.Pad

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real Book
variable {n : ℕ}

theorem Tall.rates (h : Tall n) :
    8*n*layer n (cut n)/d n ≤ (2:ℝ)^(-(n:ℝ)/50) ∧
    18*(2:ℝ)^n*midCount n/(layer n (cut n))^2 ≤ decay n ∧
    2*(2:ℝ)^(-(n:ℝ)/50) ≤ decay n := by
  have hn := h.large
  have p := h.pos
  have hp : (0:ℝ) < n := by linarith
  have c := layerPos (show cut n ≤ n by unfold cut; omega)
  have d0 : 0 < d n := by unfold d; exact_mod_cast h.window.mass.1
  have m : 0 < midCount n := layerPos (show cut n ≤ midWidth n+cut n-1 by unfold midWidth; omega)
  obtain ⟨lo,hi,mi⟩ := h.paddedLog
  have k : 1000*((n/1000:ℕ):ℝ) ≤ n := by exact_mod_cast (show 1000*(n/1000) ≤ n by omega)
  have k' : (n:ℝ) ≤ 1000*((n/1000:ℕ):ℝ)+1000 := by
    exact_mod_cast (show n ≤ 1000*(n/1000)+1000 by omega)
  have k0 : (0:ℝ) ≤ ((n/1000:ℕ):ℝ) := by positivity
  have l : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have u : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have t := h.largeLog
  have st := h.strong
  have big : 10000000000*log n ≤ (n:ℝ) := by linarith [st.1,st.2]
  have ac := log_le_log (by positivity) (centralLower n)
  rw [log_pow,log_mul (by positivity) d0.ne'] at ac
  have v := mul_le_mul_of_nonneg_right slopeUpper.le (show 0 ≤ ((n/1000:ℕ):ℝ)+1 by positivity)
  have gap := mul_le_mul_of_nonneg_right slopeGap.le k0
  have gap' : slope 952 ≤ 1000*log 2 := by linarith [slopeGap,slopeUpper]
  have lk := mul_le_mul_of_nonneg_right k (show 0 ≤ log 2 by linarith)
  have lk' := mul_le_mul_of_nonneg_right k' (show 0 ≤ log 2 by linarith)
  have nl := mul_le_mul_of_nonneg_left l hp.le
  unfold decay
  refine ⟨?_,?_,?_⟩
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),log_div (by positivity) d0.ne',
      log_mul (by positivity) c.ne',log_mul (by norm_num) hp.ne',Real.log_rpow (by norm_num)]
    linarith only [ac,h.plus,hi,v,lk,nl,u,big,t,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_mul (by positivity) m.ne',log_mul (by norm_num) (by positivity),log_pow,log_pow,
      Real.log_rpow (by norm_num)]
    push_cast
    linarith only [lo,mi,gap,gap',lk',nl,u,big,t,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<18)]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      Real.log_rpow (by norm_num),Real.log_rpow (by norm_num)]
    linarith only [nl,u,big,t]

theorem Tall.middle (h : Tall n) (early : beta n (align (cut n)) ≤ 8*n*layer n (cut n)/d n) :
    ((G n:ℝ)+center n)*midCount n/(layer n (cut n))^2 +
      8*midCount n/layer n (cut n)+beta n (align (cut n)) ≤ decay n := by
  have hn := h.large
  have c := layerPos (show cut n ≤ n by unfold cut; omega)
  have p : 0 < midCount n := layerPos (show cut n ≤ midWidth n+cut n-1 by unfold midWidth; omega)
  have v : (G n:ℝ)+center n ≤ 2^n := by
    have k := h.window.mass.2.1
    have a : G n + G n = 2^n := by
      unfold G
      rw [← mul_two,← pow_succ,Nat.sub_add_cancel (by omega)]
    exact_mod_cast (by omega : G n + center n ≤ 2^n)
  have k : layer n (cut n) ≤ 2^n := by unfold layer; exact_mod_cast Nat.choose_le_two_pow n (cut n)
  have m := mul_le_mul_of_nonneg_right v p.le
  have l := mul_le_mul_of_nonneg_right k p.le
  have a : ((G n:ℝ)+center n)*midCount n/(layer n (cut n))^2 +
      8*midCount n/layer n (cut n) ≤
      9*(2:ℝ)^n*midCount n/(layer n (cut n))^2 := by
    field_simp
    linarith
  obtain ⟨a₁,a₂,a₃⟩ := h.rates
  rw [show 18*(2:ℝ)^n*midCount n/(layer n (cut n))^2 =
    2*(9*(2:ℝ)^n*midCount n/(layer n (cut n))^2) by ring] at a₂
  linarith only [a,early,a₁,a₂,a₃]

end PermExit1P3
