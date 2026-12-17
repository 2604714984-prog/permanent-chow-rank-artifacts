module

public import PermExit1P2.HighCut
public import PermExit1P2.TinyPlan

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}
open Filter
open scoped Topology

variable {n : ℕ} {a : ℝ}

theorem orderReady (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ Set.Icc (exp (-a*√n*log n)) (3/4),
    let l := momentOrder n y
    4 < l ∧ log n ≤ l ∧ (l:ℝ) ≤ (4+2*a)*√n*log n ∧
    (power n 1 4 < l → power n 1 4/3 ≤ log (1/y)) := by
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 4),High.logRoom 6 6 (by norm_num : (0:ℝ)<1/4)]
    with n hn h g y hy
  change 4 ≤ log n at h
  change 6*log n+6 ≤ power n 1 4 at g
  have u : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ)<n := by linarith
  have v := Real.sqrt_le_sqrt u
  rw [Real.sqrt_one] at v
  have q := mul_le_mul_of_nonneg_right v (by linarith : 0 ≤ log n)
  have py := (Real.exp_pos _).trans_le hy.1
  have l : -a*√n*log n ≤ log y := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hy.1
  have z : log y ≤ 0 := Real.log_nonpos py.le (by linarith [hy.2])
  have eq := Real.log_div p.ne' py.ne'
  have lo := Nat.le_ceil (log (n/y))
  have hi := Nat.ceil_lt_add_one (show 0 ≤ log (n/y) by linarith)
  dsimp only [momentOrder]
  push_cast
  refine ⟨?_,by linarith,by linarith,?_⟩
  · exact_mod_cast (show 4 < (2:ℝ)*⌈log (n/y)⌉₊ by linarith)
  · rw [Real.log_div one_ne_zero py.ne',Real.log_one]
    intro m
    linarith

theorem coarseReady :
    ∀ᶠ n : ℕ in atTop, 4 < coarseOrder n ∧ (coarseOrder n:ℝ) ≤ 4*√n*log n := by
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 4)] with n hn h
  change 4 ≤ log n at h
  have u : (1:ℝ) ≤ n := by exact_mod_cast hn
  have v := Real.sqrt_le_sqrt u
  rw [Real.sqrt_one] at v
  have q := mul_le_mul_of_nonneg_right v (by linarith : 0 ≤ log n)
  have lo := Nat.le_ceil (log n)
  have hi := Nat.ceil_lt_add_one (show 0 ≤ log n by linarith)
  unfold coarseOrder
  push_cast
  exact ⟨by exact_mod_cast (show 4 < (2:ℝ)*⌈log n⌉₊ by linarith),by linarith⟩

def momentError (n : ℕ) :=
  power n (-1) 20+power n (-3) 40+power n (-1) 40*log n+power n (-1) 4*(log n)^2

theorem momentLimit : Tendsto momentError atTop (𝓝 0) := by
  have f := (((logMonomial 0 (1/20) (by norm_num)).add
    (logMonomial 0 (3/40) (by norm_num))).add
    (logMonomial 1 (1/40) (by norm_num))).add (logMonomial 2 (1/4) (by norm_num))
  unfold momentError
  simpa only [power,neg_div,Real.rpow_zero,one_mul,Real.rpow_one,Real.rpow_two,
    mul_comm,add_zero] using f

theorem coarseLimit : Tendsto (fun n : ℕ => power n (-1) 5*√(log n)+power n (-1) 20)
    atTop (𝓝 0) := by
  simpa only [power,neg_div,Real.sqrt_eq_rpow,Real.rpow_zero,one_mul,mul_comm,add_zero] using
    (logMonomial (1/2) (1/5) (by norm_num)).add (logMonomial 0 (1/20) (by norm_num))

