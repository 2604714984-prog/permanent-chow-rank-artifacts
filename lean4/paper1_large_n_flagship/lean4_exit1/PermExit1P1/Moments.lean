module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Finset Real
noncomputable section
namespace Perm86.P1.Hypergeom

def mass (N h k i : ℕ) : ℝ :=
  (h.choose i : ℝ) * ((N-h).choose (k-i) : ℝ) / N.choose k

def meanHG (N h k : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (k+1), mass N h k i * f i

theorem markedCount {N h k j : ℕ} (hh : h ≤ N) (hj : j ≤ k) :
    ∑ i ∈ range (k+1), h.choose i * (N-h).choose (k-i) * i.choose j =
      h.choose j * (N-j).choose (k-j) := by
  by_cases h' : j ≤ h
  · rw [← sum_range_add_sum_Ico _ (show j ≤ k+1 by omega),
      sum_eq_zero (fun i hi => by
        rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi), mul_zero]),
      zero_add, sum_Ico_eq_sum_range, show k+1-j = (k-j).succ by omega]
    conv_rhs =>
      rw [show N-j = h-j+(N-h) by omega, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp
    rw [mul_right_comm, Nat.choose_mul (Nat.le_add_right j i),
      Nat.add_sub_cancel_left, ← Nat.sub_sub, mul_assoc]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h'), zero_mul]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : h < i
    · simp [Nat.choose_eq_zero_of_lt hi]
    · simp [Nat.choose_eq_zero_of_lt (show i < j by omega)]

theorem factorialMoment {N h k j : ℕ} (hh : h ≤ N) (hk : k ≤ N) (hj : j ≤ k) :
    meanHG N h k (fun i => i.choose j) =
      (k.choose j : ℝ) * h.choose j / N.choose j := by
  have h1 : (0:ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  have h2 : (0:ℝ) < N.choose j := by exact_mod_cast Nat.choose_pos (hj.trans hk)
  unfold meanHG mass
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
  have e := congrArg Nat.cast (α := ℕ) (β := ℝ) (markedCount hh hj)
  push_cast at e
  simp only [← div_eq_mul_inv]
  rw [e, div_eq_div_iff h1.ne' h2.ne']
  have e' : (N.choose k : ℝ) * k.choose j = N.choose j * ((N-j).choose (k-j) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := N) hj
  linear_combination -(h.choose j : ℝ) * e'

theorem mass_sum {N h k : ℕ} (hh : h ≤ N) (hk : k ≤ N) :
    ∑ i ∈ range (k+1), mass N h k i = 1 := by
  simpa [meanHG] using factorialMoment hh hk (Nat.zero_le k)

theorem ratioStep {N h i : ℕ} (hh : h ≤ N) :
    (h-i)*N ≤ (N-i)*h := by
  rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm N]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hh) _

theorem chooseRatio {N h j : ℕ} (hh : h ≤ N) :
    h.choose j * N^j ≤ N.choose j * h^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j ≤ h
    · apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos j)
      rw [← mul_assoc, ← mul_assoc, Nat.mul_comm (j+1), Nat.choose_succ_right_eq,
        Nat.mul_comm (j+1), Nat.choose_succ_right_eq, pow_succ, pow_succ]
      convert Nat.mul_le_mul ih (ratioStep (i := j) hh) using 1 <;> ring
    · simp [Nat.choose_eq_zero_of_lt (show h < j+1 by omega)]

theorem mgfExpansion {N h k : ℕ} (hh : h ≤ N) (hk : k ≤ N) (v : ℝ) :
    meanHG N h k (fun i => (1+v)^i) =
      ∑ j ∈ range (k+1), (k.choose j : ℝ) * v^j * h.choose j / N.choose j := by
  have step (i : ℕ) (hi : i ∈ range (k+1)) :
      (1+v)^i = ∑ j ∈ range (k+1), (i.choose j : ℝ) * v^j := by
    rw [add_comm 1, add_pow v 1]
    simp only [one_pow, mul_one]
    simp only [mul_comm (v^_)]
    refine sum_subset (f := fun j => (i.choose j : ℝ) * v^j) (range_mono (mem_range.mp hi)) fun j _ hj => ?_
    simp [Nat.choose_eq_zero_of_lt (show i < j by simp at hj; omega)]
  unfold meanHG
  simp_rw [sum_congr rfl (s₂ := range (k+1))
    (fun i hi => congrArg (mass N h k i * ·) (step i hi))]
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_mul]
  have e := factorialMoment hh hk (mem_range_succ_iff.mp hj)
  unfold meanHG at e
  rw [e]
  ring

theorem mgfBound {N h k : ℕ} (hn : 0 < N) (hh : h ≤ N) (hk : k ≤ N)
    {v : ℝ} (hv : 0 ≤ v) :
    meanHG N h k (fun i => (1+v)^i) ≤ (1+(h:ℝ)/N*v)^k := by
  rw [mgfExpansion hh hk, add_comm 1, add_pow]
  refine sum_le_sum fun j hj => ?_
  have hpos : (0:ℝ) < N.choose j := by
    exact_mod_cast Nat.choose_pos ((mem_range_succ_iff.mp hj).trans hk)
  have hb : (h.choose j : ℝ) / N.choose j ≤ ((h:ℝ)/N)^j := by
    rw [div_pow, div_le_div_iff₀ hpos (by positivity)]
    rw [mul_comm ((h:ℝ)^j)]
    exact_mod_cast chooseRatio hh
  convert mul_le_mul_of_nonneg_left hb (show 0 ≤ (k.choose j : ℝ) * v^j by positivity)
    using 1 <;> ring

end Perm86.P1.Hypergeom
