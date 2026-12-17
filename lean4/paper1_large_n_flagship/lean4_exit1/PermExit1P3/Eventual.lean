module

public import PermExit1P3.Gauss
public import PermExit1P3.Mid
public import PermExit1P3.Margins

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real Book
variable {n : ℕ}

theorem Tall.gaussBound (h : Tall n) {u : ℕ} (hu : u ≤ n/2) (x : ℝ)
    (hx : x*n ≤ (u:ℝ)^2) :
    beta n (align (n/2-u)) ≤ 8*n*exp (-x) := by
  have hp : (0:ℝ) < n := by linarith [h.pos]
  have hd : 0 < d n := by unfold d; exact_mod_cast h.window.mass.1
  have a : -((u:ℝ)^2)/n ≤ -x := (div_le_iff₀ hp).mpr (by linarith)
  apply (beforeBound h (by omega : n/2-u ≤ n/2)).trans
  rw [div_le_iff₀ hd]
  have b := (gaussian n u hu).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr a) hd.le)
  linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ 8*(n:ℝ) by positivity)]

theorem Tall.wideBound (h : Tall n) : beta n (headAt n) ≤ 8*n*exp (-16*√n) := by
  rw [neg_mul]
  apply h.gaussBound h.window.radii.2.2
  have p : (0:ℝ) < n := by linarith [h.pos]
  have a : 4*(n:ℝ)^(3/4:ℝ) ≤ radius n := Nat.le_ceil _
  have b := pow_le_pow_left₀ (by positivity) a 2
  rw [mul_pow,sq ((n:ℝ)^(3/4:ℝ)),← rpow_add p,show (3:ℝ)/4+3/4=1/2+1 by norm_num,
      rpow_add p,rpow_one,← sqrt_eq_rpow] at b
  linarith

theorem Tall.narrowBound (h : Tall n) : beta n (narrowHead n) ≤ outsideRate n := by
  have e := h.window.radii
  have p : (0:ℝ) < n := by linarith [h.pos]
  have pos : 0 < log n := by linarith [h.largeLog]
  have a : √(20*n*log n) ≤ narrowRadius n := Nat.le_ceil _
  have b := pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2
  rw [Real.sq_sqrt (by positivity)] at b
  apply (h.gaussBound (e.2.1.trans e.2.2) (20*log n) (by linarith)).trans_eq
  rw [exp_neg,exp_nat_mul_aux p]
  unfold outsideRate
  field_simp
where
  exp_nat_mul_aux {x : ℝ} (hx : 0 < x) : exp (20*log x)=x^20 := by
    simpa only [Nat.cast_ofNat,Real.exp_log hx] using Real.exp_nat_mul (log x) 20

theorem Tall.transferBound (h : Tall n) :
    eta n ≤ exp (-12*√n) ∧ 2*eta n ≤ exp (-8*√n) ∧ eta n ≤ power4 n := by
  have p : (0:ℝ) < n := by linarith [h.pos]
  have t := h.largeLog
  have s := h.strong
  have l : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have u : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have log9 : log 9 ≤ 3 := by
    have a := log_le_log (by norm_num) (by norm_num : (9:ℝ) ≤ 2^4)
    rw [log_pow] at a
    push_cast at a
    linarith [log_two_lt_d9]
  have a : (2:ℝ)^(-(n:ℝ)/50) ≤ 8*n*exp (-16*√n) := by
    rw [rpow_def_of_pos (by norm_num)]
    apply le_trans (b:=exp (-16*√n))
    · apply exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left l p.le,s.2]
    exact le_mul_of_one_le_left (exp_pos _).le (by linarith [h.pos])
  have root : (Nat.sqrt n:ℝ) ≤ √n :=
    (Real.le_sqrt (by positivity) p.le).mpr (by exact_mod_cast Nat.sqrt_le' n)
  have b : eta n ≤ exp (-12*√n) := by
    unfold eta
    apply le_trans (mul_le_mul_of_nonneg_right
      (show (2:ℝ)^(-(n:ℝ)/50)+8*n*exp (-16*√n) ≤ 16*n*exp (-16*√n) by linarith)
        (by positivity : 0 ≤ (L_n_cost n:ℝ)))
    rw [L_n_cost,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
        ← Real.log_le_log_iff (by positivity) (by positivity),log_exp,
        log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_exp,log_pow,log_pow]
    push_cast
    linarith [s.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16),
      mul_le_mul_of_nonneg_left log9 (show 0 ≤ (Nat.sqrt n:ℝ)+1 by positivity)]
  refine ⟨b,(mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)).trans ?_,b.trans ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
        log_exp,log_exp]
    linarith [s.1]
  · unfold power4
    rw [← Real.log_le_log_iff (by positivity) (by positivity),log_exp,
      log_div (by norm_num) (by positivity),log_one,log_pow]
    push_cast
    linarith [s.1]

theorem Tall.entropy (h : Tall n) : Entropy28 n := by
  have hn := h.large
  have cutEarly := beforeBound h (by unfold cut; omega : cut n ≤ n/2)
  refine ⟨h.boards,?_,entropyConstants,?_,⟨cutEarly,h.rates.1⟩,
    h.middle cutEarly,h.wideBound,h.narrowBound,h.transferBound,(strictC11 n (by omega)).1⟩
  · have p : (cut n:ℝ) < n := by exact_mod_cast (by unfold cut; omega : cut n < n)
    refine ⟨by unfold cut; omega,by unfold cut; omega,by unfold midWidth; omega,?_⟩
    rw [div_lt_iff₀ (by linarith)]
    have a : (midWidth n:ℝ)+5*cut n < 4*n := by
      exact_mod_cast (by unfold midWidth cut; omega : midWidth n+5*cut n < 4*n)
    linarith
  · intro m hm
    have a : 0 < cut n := by unfold cut; omega
    have b : cut n < m := by simp at hm; unfold midWidth cut at *; omega
    exact ⟨a,b,entropyRounding _ _ a b⟩

theorem eventuallyM (U : P3UpstreamInterface) : ∃ N ≥ 3, ∀ n ≥ N, NumericM U n := by
  obtain ⟨a,ha,num⟩ := (scale6 U).property
  refine ⟨max a 1000000000000,ha.trans (le_max_left ..),?_⟩
  intro n hn
  have h : LocalNumeric (chosenPlan U) n := num n ((le_max_left ..).trans hn)
  exact numericOfEntropy h (Tall.entropy ⟨(le_max_right ..).trans hn,sampleLog h⟩)

end PermExit1P3
