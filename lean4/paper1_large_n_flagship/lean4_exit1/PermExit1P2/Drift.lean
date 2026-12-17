module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

def driftStar (b c₃ c₅ : ℝ) := max (22*b) (max c₃ c₅)

theorem driftStar_bounds (b c₃ c₅ : ℝ) :
    22*b ≤ driftStar b c₃ c₅ ∧ c₃ ≤ driftStar b c₃ c₅ ∧ c₅ ≤ driftStar b c₃ c₅ :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem discountLog {n D : ℝ} (T : ℕ) (hn : 0 < n) (hd : 0 ≤ D) :
    T * log (1+D/n) ≤ T*D/n := by
  have h := log_le_sub_one_of_pos (show 0 < 1+D/n by positivity)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem discountHalf {n D : ℝ} (T : ℕ) (hn : 0 < n) (hd : 0 ≤ D)
    (ht : T*D/n ≤ log 2) : 1/2 ≤ ((1+D/n)^T)⁻¹ := by
  have hp : 0 < 1+D/n := by positivity
  have h := (discountLog T hn hd).trans ht
  rw [← Real.log_pow] at h
  exact one_div_le_one_div_of_le (pow_pos hp _) ((Real.log_le_log_iff
    (pow_pos hp _) (by norm_num)).mp h) |>.trans (by simp)

def mixMean (θ y₁ y₀ : ℝ) := θ*y₁ + (1-θ)*y₀

theorem changeWeight (θ a y₁ y₀ : ℝ) :
    mixMean (θ+a) y₁ y₀ = mixMean θ y₁ y₀ + a*(y₁-y₀) := by
  unfold mixMean
  ring

theorem readIdentity (m u b y₁ y₀ z₁ z₀ shift : ℝ) :
    mixMean (u/m) (z₁-y₁+shift) (z₀-y₀+shift) =
    mixMean ((u+b)/m) z₁ z₀ - mixMean (u/m) y₁ y₀ + shift - b*(z₁-z₀)/m := by
  unfold mixMean
  ring

theorem readDrift {n m b H d db child : ℝ} (hn : 0 < n) (hb : 0 ≤ b)
    (hm : n/2 ≤ m) (hu : m ≤ n) (hp : 0 ≤ H)
    (neg : max (-d) 0 ≤ 3*H) (diff : |db-d| ≤ 8*H)
    (identity : child = H-b*db/m) :
    child ≤ (1+22*b/n)*H - b*max d 0/n := by
  have hl : max d 0 - 11*H ≤ db := by
    have h := (abs_le.mp diff).1
    have g := (le_max_left (-d) 0).trans neg
    rw [sub_le_iff_le_add, max_le_iff]
    constructor <;> linarith
  have hm' : 0 < m := by linarith
  have ha := div_le_div_of_nonneg_left (mul_nonneg hb (le_max_right d 0)) hm' hu
  have he : 11*b*H/m ≤ 22*b*H/n := by
    rw [div_le_div_iff₀ hm' hn]
    nlinarith only [mul_nonneg (mul_nonneg hb hp) (show 0 ≤ 2*m-n by linarith)]
  have hc := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hb) hm'.le
  rw [identity]
  simp only [div_eq_mul_inv] at *
  linarith

theorem discountedBudget (T : ℕ) (r cost : ℝ) (H pay : ℕ → ℝ)
    (hr : 1 ≤ r) (hc : 0 ≤ cost) (hp : ∀ i < T, 0 ≤ pay i)
    (step : ∀ i < T, H (i+1) ≤ r * H i - cost * pay i) :
    H T + cost * ∑ i ∈ range T, pay i ≤ r^T * H 0 := by
  induction T with
  | zero => simp
  | succ t ih =>
    have a := ih (fun i hi => hp i (by omega)) (fun i hi => step i (by omega))
    have g := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ r)
    have u : 0 ≤ ∑ i ∈ range t, pay i :=
      sum_nonneg fun i hi => hp i (by have := mem_range.mp hi; omega)
    rw [sum_range_succ, pow_succ]
    linarith only [g, step t (by omega), mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg hc u)]

theorem prefixBudget {T : ℕ} {n b D K : ℝ} (H pay : ℕ → ℝ)
    (hn : 0 < n) (hb : 0 < b) (hd : 0 ≤ D) (root : H 0 ≤ K/n)
    (hp : ∀ i < T, 0 ≤ pay i) (hh : ∀ i ≤ T, 0 ≤ H i)
    (step : ∀ i < T, H (i+1) ≤ (1+D/n)*H i - b/n*pay i)
    (discount : 1/2 ≤ ((1+D/n)^T)⁻¹) (t : ℕ) (ht : t ≤ T) :
    H t ≤ 2*K/n ∧ ∑ i ∈ range t, pay i ≤ 2*K/b := by
  have hr : 1 ≤ 1+D/n := by exact le_add_of_nonneg_right (by positivity)
  have a := discountedBudget t _ _ H pay hr (div_nonneg hb.le hn.le)
    (fun i hi => hp i (by omega)) (fun i hi => step i (by omega))
  have hw : (1+D/n)^T ≤ 2 := by
    rw [← one_div, le_div_iff₀ (by positivity : 0 < (1+D/n)^T)] at discount
    linarith
  have g := mul_le_mul ((pow_le_pow_right₀ hr ht).trans hw) root (hh 0 (by omega))
    (by norm_num : (0:ℝ) ≤ 2)
  have h := a.trans g
  have s : 0 ≤ ∑ i ∈ range t, pay i :=
    sum_nonneg fun i hi => hp i (by have := mem_range.mp hi; omega)
  constructor
  · rw [mul_div_assoc]
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) s)).trans h
  · have q := (le_add_of_nonneg_left (hh t ht)).trans h
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hn] at q
    rw [le_div_iff₀ hb, mul_comm]
    exact q
