module

public import PermExit1P2.EndPlan
public import PermExit1P2.SamplePlan

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter
open scoped Topology

theorem chooseStepReal {n h : ℕ} (le : h ≤ n) :
    (n.choose (h+1):ℝ)*((h:ℝ)+1) = n.choose h*((n:ℝ)-h) := by
  rw [← Nat.cast_sub le]
  exact_mod_cast Nat.choose_succ_right_eq n h

theorem openChoose {n h : ℕ} (hh : h ≤ ⌊sam*n/2⌋₊) :
    (sam/2)^h*n.choose h ≤ (Nat.choose ⌊sam*n⌋₊ h:ℝ) := by
  have hs := samHalfRange.1
  have ps : 0 < sam := by linarith
  have ss : sam ≤ 1 := by linarith [samHalfRange.2]
  induction h with
  | zero => simp
  | succ k ih =>
    let m := ⌊sam*n⌋₊
    have l : (k:ℝ)+1 ≤ sam*n/2 := by
      simpa using (Nat.le_floor_iff (by positivity : 0 ≤ sam*n/2)).mp hh
    have a : sam*n < (m:ℝ)+1 := Nat.lt_floor_add_one _
    have b : (m:ℝ) ≤ (n:ℝ) := (Nat.floor_le (by positivity : 0 ≤ sam*n)).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) ss)
    have km : k ≤ m := by exact_mod_cast (show (k:ℝ) ≤ m by linarith)
    have kn : k ≤ n := km.trans (by exact_mod_cast b)
    have d : sam/2*((n:ℝ)-k) ≤ (m:ℝ)-k := by
      linarith [mul_nonneg ps.le (Nat.cast_nonneg (α:=ℝ) k)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (k:ℝ)+1)
    rw [mul_assoc,chooseStepReal kn,chooseStepReal km,pow_succ,mul_mul_mul_comm]
    exact mul_le_mul (ih (by omega)) d
      (mul_nonneg hs.le (sub_nonneg.mpr (by exact_mod_cast kn))) (by positivity)

theorem openingReady (T : ℕ) :
    ∀ᶠ n : ℕ in atTop, T+1 ≤ ⌊sam*n/2⌋₊ ∧
      (∀ h ≤ T+1, (2/sam)^h*(n:ℝ)^(-100:ℤ) ≤ sam^2/1024) ∧
      4*power n 3 4+10+T ≤ sam*((n:ℝ)-T)/64 := by
  have hs := samHalfRange.1
  have ps : 0 < sam := by linarith
  have ss : sam ≤ 1 := by linarith [samHalfRange.2]
  have nat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have rare : Tendsto (fun n : ℕ => (2/sam)^(T+1)*(n:ℝ)^(-100:ℤ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<100)).comp nat
    simp_rw [← Real.rpow_intCast (x := (_:ℝ)) (n := (-100:ℤ))]
    simpa only [Function.comp_def,Int.cast_neg,Int.cast_ofNat,mul_zero] using
      h.const_mul ((2/sam)^(T+1))
  have g := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp nat
  filter_upwards [rare.eventually (gt_mem_nhds (by positivity : 0 < sam^2/1024)),
    nat.eventually (eventually_ge_atTop ((2000+200*(T:ℝ))/sam)),
    g.eventually (eventually_ge_atTop (512/sam)),eventually_ge_atTop 1] with n a b d e
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have r := (div_le_iff₀ ps).mp b
  refine ⟨(Nat.le_floor_iff (by positivity : 0 ≤ sam*n/2)).mpr ?_,?_,?_⟩
  · push_cast;linarith
  · intro h hh
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show 1 ≤ 2/sam from (le_div_iff₀ ps).mpr (by linarith)) hh)
      (by positivity : 0 ≤ (n:ℝ)^(-100:ℤ))).trans a.le
  · have h : (n:ℝ)^(1/4:ℝ)*power n 3 4 = n := by
      rw [power,← Real.rpow_add pn]
      norm_num
    have l := mul_le_mul_of_nonneg_right ((div_le_iff₀ ps).mp d)
      (show 0 ≤ power n 3 4 by unfold power;positivity)
    change 512*power n 3 4 ≤ (n:ℝ)^(1/4:ℝ)*sam*power n 3 4 at l
    rw [mul_right_comm,h] at l
    linarith [mul_le_mul_of_nonneg_right ss (Nat.cast_nonneg (α:=ℝ) T)]

