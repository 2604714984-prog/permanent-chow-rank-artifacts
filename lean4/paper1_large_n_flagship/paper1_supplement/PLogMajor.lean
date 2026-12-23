import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Appendix B, the scalar implication of multiplicative majorization.
Compare logarithms only where the left sequence is positive. The tangent
inequality for exp and finite summation by parts suffice at every r > 0.
-/

noncomputable section
namespace Paper1.Schatten
open Finset

/-- Summation by parts for a nonnegative decreasing weight and a sequence
with nonnegative prefix sums. -/
private theorem weighted_prefix {d : ℕ} {w g : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (mw : Antitone w) (hg : ∀ k ≤ d, 0 ≤ ∑ i ∈ range k, g i) :
    0 ≤ ∑ i ∈ range d, w i * g i := by
  have aux (k : ℕ) (hk : k ≤ d) :
      w k * (∑ i ∈ range k, g i) ≤ ∑ i ∈ range k, w i * g i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := mul_le_mul_of_nonneg_right (mw (Nat.le_succ k)) (hg _ hk)
      apply h.trans
      rw [sum_range_succ, sum_range_succ, mul_add]
      exact add_le_add (ih (Nat.le_of_succ_le hk)) le_rfl
  exact (mul_nonneg (hw d) (hg d le_rfl)).trans (aux d le_rfl)

/-- Prefix product bounds for two nonnegative decreasing sequences imply
the corresponding sum bound for all positive real powers. Entries after
the last positive term and the empty sequence are allowed. -/
theorem powers {d : ℕ} {a b : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ma : Antitone a) (mb : Antitone b)
    (h : ∀ k ≤ d, ∏ i ∈ Finset.range k, a i ≤ ∏ i ∈ Finset.range k, b i)
    {r : ℝ} (hr : 0 < r) :
    ∑ i ∈ Finset.range d, a i ^ r ≤ ∑ i ∈ Finset.range d, b i ^ r := by
  have pos (k : ℕ) (hk : k < d) (hka : 0 < a k) : 0 < b k := by
    have pa : 0 < ∏ i ∈ range (k + 1), a i :=
      prod_pos (fun i hi => hka.trans_le (ma (Nat.le_of_lt_succ (mem_range.mp hi))))
    have pb := pa.trans_le (h (k + 1) hk)
    rw [prod_range_succ] at pb
    refine lt_of_le_of_ne (hb k) (fun e => ?_)
    rw [← e, mul_zero] at pb
    exact lt_irrefl _ pb
  let g (i : ℕ) := if 0 < a i then (Real.log (b i) - Real.log (a i)) * r else 0
  have hg (k : ℕ) (hk : k ≤ d) : 0 ≤ ∑ i ∈ range k, g i := by
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hka : 0 < a k
      · have pa : ∀ i ∈ range (k + 1), 0 < a i :=
          fun i hi => hka.trans_le (ma (Nat.le_of_lt_succ (mem_range.mp hi)))
        have pb : ∀ i ∈ range (k + 1), 0 < b i :=
          fun i hi => (pos k hk hka).trans_le (mb (Nat.le_of_lt_succ (mem_range.mp hi)))
        have hlog := Real.log_le_log (prod_pos pa) (h _ hk)
        rw [Real.log_prod (fun i hi => (pa i hi).ne'),
            Real.log_prod (fun i hi => (pb i hi).ne')] at hlog
        have he : ∑ i ∈ range (k + 1), g i =
            ∑ i ∈ range (k + 1), (Real.log (b i) - Real.log (a i)) * r :=
          sum_congr rfl (fun i hi => ite_eq_left (pa i hi))
        rw [he, ← sum_mul, sum_sub_distrib]
        exact mul_nonneg (sub_nonneg.mpr hlog) hr.le
      · have hz : g k = 0 := ite_eq_right hka
        rw [sum_range_succ, hz, add_zero]
        exact ih (Nat.le_of_succ_le hk)
  have hw : 0 ≤ ∑ i ∈ range d, a i ^ r * g i :=
    weighted_prefix (w := fun i => a i ^ r) (fun i => Real.rpow_nonneg (ha i) r)
      (fun i _ hij => Real.rpow_le_rpow (ha _) (ma hij) hr.le) hg
  have tangent (i : ℕ) (hi : i ∈ range d) : a i ^ r + a i ^ r * g i ≤ b i ^ r := by
    by_cases hai : 0 < a i
    · have hbi := pos i (mem_range.mp hi) hai
      calc
        _ = a i ^ r * (g i + 1) := by rw [mul_add, mul_one, add_comm]
        _ ≤ a i ^ r * Real.exp (g i) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.rpow_nonneg (ha i) r)
        _ = b i ^ r := by
          rw [Real.rpow_def_of_pos hai, Real.rpow_def_of_pos hbi, ← Real.exp_add]
          congr 1
          unfold g
          rw [ite_eq_left hai, sub_mul, add_comm, sub_add_cancel]
    · rw [le_antisymm (le_of_not_gt hai) (ha i), Real.zero_rpow hr.ne', zero_mul, zero_add]
      exact Real.rpow_nonneg (hb i) r
  have bound := sum_le_sum tangent
  rw [sum_add_distrib] at bound
  exact (le_add_of_nonneg_right hw).trans bound

end Paper1.Schatten
