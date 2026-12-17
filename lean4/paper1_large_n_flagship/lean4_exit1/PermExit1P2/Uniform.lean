module

public import PermExit1P2.TreeScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Filter

/-- 固定常数后取得统一的折扣起点。 -/
theorem discountThreshold {α D C : ℝ} (hα : α < 1) (hd : 0 ≤ D) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ t : ℕ, (t:ℝ) ≤ C*n^α →
      (t:ℝ)*D/n ≤ log 2 ∧ 1/2 ≤ ((1+D/n)^t)⁻¹ := by
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have g : Tendsto (fun n : ℕ => (n:ℝ)^(1-α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1 (g.eventually (eventually_ge_atTop (C*D/log 2)))
  refine ⟨max 1 M,le_max_left _ _, fun n hn t ht => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast ((max_le_iff.mp hn).1 : 1 ≤ n)
  have h := (div_le_iff₀ hlog).mp (hM n (max_le_iff.mp hn).2)
  have e : (n:ℝ)^(1-α)*n^α = n := by rw [← Real.rpow_add hn',sub_add_cancel,Real.rpow_one]
  have a : (t:ℝ)*D/n ≤ log 2 := by
    rw [div_le_iff₀ hn']
    calc
      _ ≤ C*D*n^α := (mul_le_mul_of_nonneg_right ht hd).trans_eq (by ring)
      _ ≤ (n:ℝ)^(1-α)*log 2*n^α := mul_le_mul_of_nonneg_right h (by positivity)
      _ = log 2*n := by rw [mul_comm _ (log 2),mul_assoc,e]
  exact ⟨a,discountHalf t hn' hd a⟩

theorem sharedDiscountStart (b : ℕ) (c₃ c₅ : ℝ) (opening : ℕ) :
    let D := driftStar b c₃ c₅
    22*b ≤ D ∧ c₃ ≤ D ∧ c₅ ≤ D ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1/2 ≤ ((1+D/n)^⌈2*power n 19 20⌉₊)⁻¹) ∧
      (((opening+trialLimit n:ℕ):ℝ)*D/n ≤ log 2 ∧
        1/2 ≤ ((1+D/n)^(opening+trialLimit n))⁻¹) := by
  let D := driftStar b c₃ c₅
  obtain ⟨a,d,f⟩ := driftStar_bounds b c₃ c₅
  have hd : 0 ≤ D := le_trans (by positivity) a
  obtain ⟨N,hN,P⟩ := discountThreshold (C:=3) (show (19:ℝ)/20 < 1 by norm_num) hd
  obtain ⟨M,_,Q⟩ := discountThreshold (C:=(opening:ℝ)+1) (show (17:ℝ)/20 < 1 by norm_num) hd
  refine ⟨a,d,f,max N M,fun n hn => ?_⟩
  obtain ⟨p,q⟩ := max_le_iff.mp hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hN.trans p
  constructor
  · apply (P n p _ ?_).2
    unfold power
    have hh : 1 ≤ (n:ℝ)^((19:ℝ)/20) := Real.one_le_rpow hn' (by norm_num)
    linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(n:ℝ)^((19:ℝ)/20)))]
  · apply Q n q
    unfold trialLimit power
    rw [Nat.cast_add]
    have hh : 1 ≤ (n:ℝ)^((17:ℝ)/20) := Real.one_le_rpow hn' (by norm_num)
    linarith [Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^((17:ℝ)/20)),
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) opening)]

variable {src : P2NumericInterface} {b : ℕ} {hb : 3 ≤ b}

theorem FixedDegreePlan.eventualDiscount (p : FixedDegreePlan src b hb) (opening : ℕ) :
    ∃ N ≥ p.N, ∀ n, ∀ _hn : N ≤ n, ∀ h : p.N ≤ n,
      let m := p.fine n h
      m.drift = (m.high 5 (Or.inr rfl)).prefix.drift ∧ 22*b ≤ m.drift ∧
      ((opening+trialLimit n:ℕ):ℝ)*m.drift/n ≤ log 2 ∧ Discount m (opening+trialLimit n) := by
  obtain ⟨c,d,h⟩ := (p.fine p.N le_rfl).same
  obtain ⟨_,_,_,N,hN⟩ := sharedDiscountStart b c d opening
  refine ⟨max p.N N,le_max_left _ _,fun n hn he => ?_⟩
  let m := p.fine n he
  have e : m.drift = driftStar b c d :=
    ((p.uniform n p.N he le_rfl).2.2 3 (Or.inl rfl)).2.trans (h 3 (Or.inl rfl))
  have t := (hN n (max_le_iff.mp hn).2).2
  rw [← e] at t
  exact ⟨m.driftBound.2,m.driftBound.1,t⟩
