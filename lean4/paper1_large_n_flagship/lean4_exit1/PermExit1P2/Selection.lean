module

public import PermExit1P2.TreeScale

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

variable {src : P2NumericInterface} {n : ℕ} {e : EndPlan src}

theorem harmonicCut (a : SelectScale n e) (D : ℕ → ℝ)
    (nn : ∀ i < trialLimit n, 0 ≤ D i)
    (budget : ∑ i ∈ range (trialLimit n), D i ≤ e.base.caps.read/e.span.rate) :
    ∃ t ∈ Ico (firstTrial n) (trialLimit n),
      t*D t ≤ 40*e.base.caps.read/(e.span.rate*log n) := by
  let c := 40*e.base.caps.read/(e.span.rate*log n)
  obtain ⟨ha,hb,h,hp⟩ := a.interval
  have hc := e.base.read.2
  have hl : 0 < e.span.rate := by linarith [e.order.2.1]
  have hg : 0 < log n := by linarith
  have hz : 0 ≤ c := by unfold c;positivity
  have g : ∑ i ∈ Ico (firstTrial n) (trialLimit n), D i ≤
      ∑ i ∈ Ico (firstTrial n) (trialLimit n), c*(1/i) := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
      (fun i hi _ => nn i (mem_range.mp hi)) : _ ≤ ∑ i ∈ range (trialLimit n), D i)
    rw [← mul_sum]
    apply budget.trans
    exact le_trans (by unfold c;field_simp;exact le_refl _) (mul_le_mul_of_nonneg_left h hz)
  obtain ⟨t,ht,he⟩ := exists_le_of_sum_le (nonempty_Ico.mpr hb) g
  have hpos : (0:ℝ) < t := by exact_mod_cast (ha.trans (mem_Ico.mp ht).1)
  refine ⟨t,ht,?_⟩
  rw [mul_one_div] at he
  rw [mul_comm]
  exact (le_div_iff₀ hpos).mp he

theorem selectGood {α : Type} (S : Finset α) (p f : α → ℝ) (good : α → Prop)
    [DecidablePred good] (nn : ∀ i ∈ S, 0 ≤ p i) (mass : ∑ i ∈ S, p i = 1)
    {C q : ℝ} (floorBound : ∀ i ∈ S, -C ≤ f i)
    (bad : ∑ i ∈ S with ¬good i, p i = q) (hq : q < 1) :
    ∃ i ∈ S, good i ∧ f i ≤ ((∑ i ∈ S, p i*f i)+C*q)/(1-q) := by
  let U := S.filter good
  let V := S.filter (fun i => ¬ good i)
  have m : ∑ i ∈ U, p i = 1-q := by
    have g := sum_filter_add_sum_filter_not S good p
    rw [mass,bad] at g
    unfold U
    linarith
  have ne : U.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    rw [he,sum_empty] at m
    linarith
  obtain ⟨i,hi,h⟩ := U.exists_min_image f ne
  have g : (1-q)*f i ≤ ∑ j ∈ U, p j*f j := by
    rw [← m,sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj) (nn j (mem_filter.mp hj).1)
  have d : q*(-C) ≤ ∑ j ∈ V, p j*f j := by
    rw [← bad,sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (floorBound j (mem_filter.mp hj).1)
      (nn j (mem_filter.mp hj).1)
  obtain ⟨a,b⟩ := mem_filter.mp hi
  refine ⟨i,a,b,?_⟩
  rw [le_div_iff₀ (by linarith : 0 < 1-q)]
  have e : (∑ j ∈ U, p j*f j)+(∑ j ∈ V, p j*f j) = ∑ j ∈ S, p j*f j :=
    sum_filter_add_sum_filter_not S good _
  linarith

theorem scoreCap (a : SelectScale n e) (A S next : ℝ)
    (couple : S = (1-e.span.rate)/e.span.rate*A) (read : A ≤ e.base.caps.read)
    (cut : next ≤ 40*e.base.caps.read/(e.span.rate*log n))
    {q : ℝ} (hq : q ≤ a.tree.bad) :
    ((1+3/(e.span.L:ℝ))*S - A + √(log n)*next + e.base.caps.read*q)/(1-q) ≤
      e.base.caps.read*e.span.excess+a.tree.selectionError := by
  let C := e.base.caps.read
  let X := e.span.excess
  let p := e.span.rate
  let d := a.tree.bad
  have hl : 0 < log n := by linarith [a.interval.2.2.2]
  have hp : 0 < p := by unfold p;linarith [e.order.2.1]
  have hc : 0 < C := e.base.read.2
  have hx : 0 ≤ X := a.score
  have hh : d < 1/2 := a.mass.2
  have hd : 0 ≤ d := a.mass.1
  have ht : q ≤ d := hq
  have hw : 0 < 1-d := by linarith
  have hu : 0 < 1-q := by linarith
  let err := 40*C/(p*√(log n))
  have he : √(log n)*next ≤ err := by
    apply (mul_le_mul_of_nonneg_left cut (sqrt_nonneg _)).trans_eq
    unfold err C p
    have hy : 0 < e.span.rate := hp
    field_simp
    rw [sq_sqrt hl.le,mul_comm]
  have hg : (1+3/(e.span.L:ℝ))*S - A ≤ C*X := by
    rw [couple]
    apply le_trans _ (mul_le_mul_of_nonneg_right read hx)
    unfold X SpanChoice.excess
    exact le_of_eq (by ring)
  have hpos : 0 ≤ err := by unfold err;positivity
  change _ ≤ C*X+(err+C*(1+X)*d)/(1-d)
  calc
    _ ≤ (C*X+err+C*d)/(1-q) := div_le_div_of_nonneg_right
      (add_le_add (add_le_add hg he) (mul_le_mul_of_nonneg_left ht hc.le)) hu.le
    _ ≤ (C*X+err+C*d)/(1-d) := div_le_div_of_nonneg_left (by positivity) hw (by linarith)
    _ = _ := by field_simp;ring

def selectionCost (e : EndPlan src) (n : ℕ) (A S D : ℝ) :=
  (1+3/(e.span.L:ℝ))*S-A+√(log n)*D

theorem jointSelection (a : SelectScale n e) {α : Type} (tables : Finset α)
    (p : α → ℝ) (good : α → Prop) [DecidablePred good]
    (nn : ∀ i ∈ tables, 0 ≤ p i) (mass : ∑ i ∈ tables, p i = 1)
    (bad : ∑ i ∈ tables with ¬good i, p i ≤ a.tree.bad)
    (A S D : ℕ → α → ℝ)
    (scores : ∀ t < trialLimit n, ∀ i ∈ tables,
      A t i ≤ e.base.caps.read ∧ 0 ≤ S t i ∧ 0 ≤ D t i)
    (couple : ∀ t < trialLimit n,
      ∑ i ∈ tables, p i*S t i = (1-e.span.rate)/e.span.rate * ∑ i ∈ tables, p i*A t i)
    (budget : ∑ t ∈ range (trialLimit n), ∑ i ∈ tables, p i*D t i ≤
      e.base.caps.read/e.span.rate) :
    ∃ t ∈ Ico (firstTrial n) (trialLimit n),
    t*(∑ i ∈ tables, p i*D t i) ≤ 40*e.base.caps.read/(e.span.rate*log n) ∧
    ∃ i ∈ tables, good i ∧ selectionCost e n (A t i) (S t i) (t*D t i) ≤
      e.base.caps.read*e.span.excess+a.tree.selectionError := by
  obtain ⟨t,ht,cut⟩ := harmonicCut a _ (fun t ht => sum_nonneg (fun i hi =>
    mul_nonneg (nn i hi) (scores t ht i hi).2.2)) budget
  have hu := (mem_Ico.mp ht).2
  let f := fun i => selectionCost e n (A t i) (S t i) (t*D t i)
  have lower : ∀ i ∈ tables, -e.base.caps.read ≤ f i := by
    intro i hi
    obtain ⟨ha,hs,hd⟩ := scores t hu i hi
    have u : 0 ≤ (1+3/(e.span.L:ℝ))*S t i := by positivity
    have v : 0 ≤ √(log n)*(t*D t i) := by positivity
    unfold f selectionCost
    linarith
  obtain ⟨i,hi,hg,hf⟩ := selectGood tables p f good nn mass lower rfl
    (lt_of_le_of_lt bad (by linarith [a.mass.2]))
  refine ⟨t,ht,cut,i,hi,hg,hf.trans ?_⟩
  have ub : ∑ i ∈ tables, p i*A t i ≤ e.base.caps.read := by
    apply le_trans (sum_le_sum (s:=tables) fun j hj =>
      mul_le_mul_of_nonneg_left (scores t hu j hj).1 (nn j hj))
    rw [← sum_mul,mass,one_mul]
  have eq : ∑ i ∈ tables, p i*f i =
      (1+3/(e.span.L:ℝ))*(∑ i ∈ tables, p i*S t i)-(∑ i ∈ tables, p i*A t i)+
        √(log n)*(t*∑ i ∈ tables, p i*D t i) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold f selectionCost
    ring
  rw [eq]
  exact scoreCap a _ _ _ (couple t hu) ub cut bad
