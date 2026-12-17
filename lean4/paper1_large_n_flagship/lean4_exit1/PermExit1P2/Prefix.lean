module

public import PermExit1P2.Scales

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

variable {α : Type}

/-- 每个候选是一对深度和前缀。分母为零时逐点证明该费用为零。 -/
theorem simultaneousFour (S : Finset α) (hs : S.Nonempty)
    (cost : Fin 4 → α → ℝ) (bound : Fin 4 → ℝ)
    (nn : ∀ i, ∀ x ∈ S, 0 ≤ cost i x) (pos : ∀ i, 0 ≤ bound i)
    (avg : ∀ i, ∑ x ∈ S, cost i x ≤ S.card*bound i) :
    ∃ x ∈ S, ∀ i, cost i x ≤ 4*bound i := by
  let F := fun i x => cost i x*(bound i)⁻¹
  have g : ∀ i, ∑ x ∈ S, F i x ≤ S.card := by
    intro i
    unfold F
    rw [← sum_mul]
    rcases (pos i).eq_or_lt with he|hp
    · rw [← he,inv_zero,mul_zero];positivity
    · rw [← div_eq_mul_inv]
      exact (div_le_iff₀ hp).mpr (avg i)
  have h : ∑ x ∈ S, ∑ i : Fin 4, F i x ≤ ∑ _x ∈ S, (4:ℝ) := by
    rw [sum_comm]
    exact (sum_le_sum fun i _ => g i).trans_eq (by simp [mul_comm])
  obtain ⟨x,hx,hv⟩ := exists_le_of_sum_le hs h
  refine ⟨x,hx,fun i => ?_⟩
  rcases (pos i).eq_or_lt with he|hp
  · have a := (single_le_sum (nn i) hx).trans (avg i)
    rw [← he,mul_zero] at a ⊢
    exact a
  · have u : ∀ j ∈ (univ : Finset (Fin 4)), 0 ≤ F j x :=
      fun j _ => mul_nonneg (nn j x hx) (inv_nonneg.mpr (pos j))
    have a := (single_le_sum u (mem_univ i)).trans hv
    unfold F at a
    rw [← div_eq_mul_inv] at a
    exact (div_le_iff₀ hp).mp a

theorem prefixSum {n b : ℕ} {c : ℝ} (p : PrefixScale n b c) (hn : 0 < n)
    (P D cost : ℕ → ℝ) (h₀ : ∀ t ≤ ⌈2*power n 19 20⌉₊, 0 ≤ D t ∧ D t ≤ P t)
    (nn : ∀ t < ⌈2*power n 19 20⌉₊, 0 ≤ cost t)
    (step : ∀ t < ⌈2*power n 19 20⌉₊, P (t+1) ≤ (1+p.drift/n)*P t-b/(n:ℝ)*cost t) :
    (∀ t ≤ ⌈2*power n 19 20⌉₊, D t ≤ 2*P 0) ∧
    ∑ i ∈ range ⌈2*power n 19 20⌉₊, cost i ≤ 2*n*P 0/b := by
  have hp : 0 < (n:ℝ) := by positivity
  have hb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by have := p.fixed.1;omega)
  have e := prefixBudget P cost hp hb p.discount.1.le
    (show P 0 ≤ (n:ℝ)*P 0/n by rw [mul_div_cancel_left₀ _ hp.ne'])
    nn (fun t ht => (h₀ t ht).1.trans (h₀ t ht).2) step p.discount.2
  constructor
  · intro t ht
    apply (h₀ t ht).2.trans
    apply (e t ht).1.trans_eq
    field_simp
  · rw [mul_assoc]
    exact (e _ le_rfl).2

theorem entropyOne {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x*log (x/y) ≤ x*(x/y-1) := by
  rcases hx.eq_or_lt with e|h
  · rw [← e];simp
  exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) h.le

theorem entropyGap {p a d : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hy : 0 < mixMean p a d) :
    let y := mixMean p a d
    p*(a*log (a/y))+(1-p)*(d*log (d/y)) ≤ |a-d| := by
  let y := mixMean p a d
  have he : 0 < y := hy
  have hq := sub_nonneg.mpr hp.2
  have h₀ := hp.1
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (entropyOne ha he) h₀)
    (mul_le_mul_of_nonneg_left (entropyOne hd he) hq))
  have eq : p*(a*(a/y-1))+(1-p)*(d*(d/y-1)) = p*(1-p)*(a-d)^2/y := by
    field_simp
    unfold y mixMean
    ring
  rw [eq, div_le_iff₀ he]
  rcases le_total d a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have h₁ : p*(1-p)*(a-d) ≤ y := by
      unfold y mixMean
      nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.mpr h),
        mul_nonneg h₀ hd,mul_nonneg hq hd]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have h₁ : p*(1-p)*(d-a) ≤ y := by
      unfold y mixMean
      linarith only [mul_nonneg (sq_nonneg (1-p)) (sub_nonneg.mpr h),ha]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h)]

theorem entropyToGrowth {m y z forward back swap C W : ℝ}
    (hm : 0 < m) (caps : forward ≤ C*(z-y+W))
    (balance : back = forward+z-y) (exitBound : swap ≤ forward+back)
    (entropy : y*log (1/y) ≤ 2*m*swap) (hc : 0 ≤ C) :
    y*log (1/y)/(2*m*(2*C+1)) - (2*C/(2*C+1))*W ≤ z-y := by
  rw [sub_le_iff_le_add]
  field_simp
  linarith only [entropy,mul_le_mul_of_nonneg_left caps hm.le,
    mul_le_mul_of_nonneg_left exitBound hm.le,congrArg (fun t => m*t) balance]
