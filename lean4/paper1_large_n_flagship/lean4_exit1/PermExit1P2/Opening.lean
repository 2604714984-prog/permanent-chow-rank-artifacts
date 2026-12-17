module

public import PermExit1P2.EveryTable
public import PermExit1P2.Forcing

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

theorem bernRateMono {α : Type} [DecidableEq α] (S : Finset α) (F : Finset α → ℝ)
    (h : ∀ i T, F T ≤ F (insert i T)) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    bernOver S p F ≤ bernOver S q F := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp [bernOver]
  | @insert i S hi ih =>
    rw [bernInsert hi,bernInsert hi]
    have a := ih F h
    have b := ih (fun T => F (insert i T)) (fun j T => by
      rw [insert_comm]; exact h j _)
    have e : bernOver S q F ≤ bernOver S q (fun T => F (insert i T)) := by
      apply sum_le_sum
      intro T _
      have h₀ := hp.trans hpq
      have h₁ := sub_nonneg.mpr hq
      exact mul_le_mul_of_nonneg_left (h i T) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr (hpq.trans hq)),
      mul_le_mul_of_nonneg_left b hp,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hpq)]

universe u
variable {K : Type u} [Field K] {n : ℕ} {src : P2NumericInterface} {e : EndPlan src}

theorem nullityInsert (L : Parent K n) (i : Fin n) (S : Finset (Fin n)) :
    nullity L S ≤ nullity L (insert i S) := by
  by_cases hi : i ∈ S
  · rw [insert_eq_of_mem hi]
  have e : dim (span K {L i}) ≤ 1 := by
    by_cases h : L i = 0
    · rw [h,span_zero_singleton]; simp [dim]
    · simp [dim,finrank_span_singleton h]
  have a : dim (span K {L i} ⊔ slotSpan L S) ≤ dim (span K {L i}) + dim (slotSpan L S) := by
    unfold dim
    exact_mod_cast (Nat.le.intro (finrank_sup_add_finrank_inf_eq (span K {L i}) (slotSpan L S)))
  unfold nullity
  rw [spanInsert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  linarith

theorem expOpen (t : ℕ) : t ≤ 2^t-1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h : 0 < 2^t := by positivity
    rw [pow_succ]
    omega

/-- 提高率的无条件均值只用一次。所有可能的开头读集同时通过活性检验。 -/
theorem SelectScale.allOpen (q : SelectScale n e) (L : Parent K n)
    (mean : forcedMean L ∅ q.tree.rates.rate ≤ q.tree.raised.error)
    (R : Finset (Fin n)) (hr : R.card ≤ 2^q.tree.opening.data.T-1) :
    forcedMean L R q.tree.rates.ρ ≤ q.tree.rates.stop := by
  let x := q.tree.rates.rate
  let p := q.tree.rates.ρ
  have hp : 0 < p := q.tree.rateRange.1
  have hx : p < x := by
    have l := e.order.2.1
    have a : p < 1 := q.tree.rateRange.2
    have d : e.span.rate+(1-e.span.rate)*p < x := q.tree.order.2.2.1
    nlinarith
  have x₀ := hp.trans hx
  have x₁ : x ≤ 1 := by have h : x < 1/2 := q.tree.order.2.2.2.1; linarith
  have g : forcedMean L R p ≤ forcedMean L R x := by
    rw [bernForced, bernForced]
    apply bernRateMono _ _ _ hp.le hx.le x₁
    intro i T
    rw [union_insert]
    exact nullityInsert L _ _
  have a := sampleForced q.tree.raised L mean R
  have hE : 0 ≤ q.tree.raised.error := by
    apply le_trans _ mean
    have hz := sub_nonneg.mpr x₁
    apply sum_nonneg
    intro i _
    apply mul_nonneg _ (nullityNonneg _ _)
    change 0 ≤ x^i.card*(1-x)^(n-i.card)
    positivity
  have b : (x^R.card)⁻¹ ≤ (x^(2^q.tree.opening.data.T-1:ℕ))⁻¹ :=
    by simpa only [one_div] using one_div_le_one_div_of_le (by positivity)
         (pow_le_pow_of_le_one x₀.le x₁ hr)
  have hstop : 0 < q.tree.rates.stop := by
    change 0 < p^2/100
    positivity
  have f := (div_lt_iff₀ hstop).mp q.mass.2
  apply (g.trans a).trans
  apply (mul_le_mul_of_nonneg_right b hE).trans
  rw [mul_comm]
  exact f.le.trans (by linarith)

variable [CharZero K] {L : Parent K n} {n2 : 2 ≤ n} {I : P2BridgeInterface K n}
    {A : LocalInput I L n2} {B : StrictMax A}

theorem ReadTree.startLower {r : TreeScale n e} (tree : ReadTree A B r.config)
    (laws : P2SliceInterface A) (live : forcedMean L ∅ r.rates.ρ ≤ r.rates.stop)
    {b : ℕ} (hb : 1 ≤ b) (hu : b ≤ e.span.L+3) :
    -(b:ℝ)/n ≤ tree.root.gap b := by
  let i : Fin n := ⟨0,by omega⟩
  have hi : i ∈ tree.root.free := by simp [Cursor.free,root]
  have g := Cursor.liveBandOfSlices (r:=r) (v:=tree.root) laws
    (tree.common laws ∅ (t:=0) rfl) hb hu (by simp [root]) live i hi
  have a := g.step.basic.1
  rw [tree.root.weighted i b g.lower g.upper,
      tree.root.weighted i 0 g.lower (by have := g.upper;omega)] at a
  rw [neg_div,neg_le_iff_add_nonneg]
  simpa only [Cursor.gap,mul_one_div,add_comm] using a

/-- 这里仅使用 (17) 的上帽。根下界来自提高率抽样与真实根片。 -/
theorem everyTableFromRaisedMean (q : SelectScale n e) (tree : ReadTree A B q.tree.config)
    (laws : P2SliceInterface A)
    (mean : forcedMean L ∅ q.tree.rates.rate ≤ q.tree.raised.error)
    (b : ℕ) (hb : b=3 ∨ b=e.span.L+3)
    (cap₃ : tree.root.shifted 3 ≤ q.tree.threeFine.caps.K/n)
    (cap : b=e.span.L+3 → tree.root.shifted (e.span.L+3) ≤ q.tree.longFine.caps.K/n) :
    CylinderLaw tree ∧ LivePinLaw q.tree L ∧
    (b=3 → TableLaw tree q.tree.threeFine) ∧ (b=e.span.L+3 → TableLaw tree q.tree.longFine) ∧
    ∀ R : Finset (Fin n), R.card ≤ q.tree.opening.data.T →
      forcedMean L R q.tree.rates.ρ ≤ q.tree.rates.stop := by
  have h := q.allOpen L mean ∅ (by simp)
  obtain ⟨a,d,f,g⟩ := everyTableWithRoots q.tree tree laws b hb
    ⟨tree.startLower laws h (by decide) (by omega),cap₃⟩
    (fun he => ⟨tree.startLower laws h (by omega) le_rfl, cap he⟩)
  exact ⟨a,d,f,g,fun R hr => q.allOpen L mean R (hr.trans (expOpen _))⟩
