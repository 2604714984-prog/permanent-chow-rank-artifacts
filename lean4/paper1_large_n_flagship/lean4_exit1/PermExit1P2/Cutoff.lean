module

public import PermExit1P2.FlagBudget

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {src : P2NumericInterface}
    {e : EndPlan src} {r : TreeScale n e} {q : SelectScale n e}

theorem flagNonneg (e : EndPlan src) (ξ : Flags n) : 0 ≤ bernWeight e.span.rate ξ := by
  have hp : 0 < e.span.rate := by linarith [e.order.2.1]
  have hu : 0 ≤ 1-e.span.rate := by linarith [e.order.2.2.1]
  unfold bernWeight
  positivity

theorem flagMass (p : ℝ) (n : ℕ) : ∑ ξ : Flags n, bernWeight p ξ = 1 := by
  simpa [bernWeight,bernOver] using bernConst (univ : Flags n) p 1

namespace ReadTree
variable (tree : ReadTree A B r.config)

theorem jointRead (caps : TableLaw tree r.threeFine) (t : ℕ) (ht : t ≤ trialLimit n) :
    flagAvg e.span.rate (tree.readTotal t) ≤ e.base.caps.read := by
  unfold flagAvg
  apply le_trans (sum_le_sum (s:=univ) fun ξ _ =>
    mul_le_mul_of_nonneg_left (tree.readBudget caps ξ t ht) (flagNonneg e ξ))
  rw [← sum_mul,flagMass,one_mul]

theorem jointFees (caps : TableLaw tree r.threeFine) :
    ∑ t ∈ range (trialLimit n), flagAvg e.span.rate (tree.nextFee t) ≤
      e.base.caps.read/e.span.rate := by
  have h := tree.jointRead caps (trialLimit n) le_rfl
  have hp : 0 < e.span.rate := by linarith [e.order.2.1]
  have he : ∀ t, flagAvg e.span.rate (tree.nextFee t) =
      flagAvg e.span.rate (tree.readAt t)*(e.span.rate)⁻¹ := by
    intro t
    have g : flagAvg e.span.rate (tree.nextFee t) =
        flagAvg e.span.rate (tree.readAt t)+flagAvg e.span.rate (tree.skipAt t) := by
      simp only [flagAvg,nextFee,mul_add,sum_add_distrib]
    rw [g,tree.chargeSplit]
    field_simp
    ring
  simp only [he]
  rw [← sum_mul,← flagSum _ _ tree.readAt,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right h hp.le

theorem chargesNonneg (ξ : Flags n) (t : ℕ) :
    0 ≤ tree.skipTotal t ξ ∧ 0 ≤ tree.nextFee t ξ := by
  have h := tree.feeNonneg ξ (r.opening.data.T+t)
  exact ⟨sum_nonneg fun i _ => (tree.feeNonneg ξ _).2,add_nonneg h.1 h.2⟩

def costAt (t : ℕ) (ξ : Flags n) :=
  selectionCost e n (tree.readTotal t ξ) (tree.skipTotal t ξ) (t*tree.nextFee t ξ)

def price (t : ℕ) :=
  let b := badMass r L tree.openSites
  (flagAvg e.span.rate (tree.costAt t)+e.base.caps.read*b)/(1-b)

theorem priceUpper (q : SelectScale n e) (tr : ReadTree A B q.tree.config)
    (caps : TableLaw tr q.tree.threeFine) {t : ℕ} (ht : t < trialLimit n)
    (bad : badMass q.tree L tr.openSites ≤ q.tree.bad)
    (cut : t*flagAvg e.span.rate (tr.nextFee t) ≤ 40*e.base.caps.read/(e.span.rate*log n)) :
    tr.price t ≤ e.base.caps.read*e.span.excess+q.tree.selectionError := by
  have eq : flagAvg e.span.rate (tr.costAt t) =
      (1+3/(e.span.L:ℝ))*flagAvg e.span.rate (tr.skipTotal t)-
      flagAvg e.span.rate (tr.readTotal t)+√(log n)*(t*flagAvg e.span.rate (tr.nextFee t)) := by
    unfold flagAvg
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro ξ _
    unfold costAt selectionCost
    ring
  unfold price
  dsimp only
  rw [eq]
  exact scoreCap q _ _ _ (tr.totalCoupling t) (tr.jointRead caps t ht.le) cut bad

theorem cutoff (q : SelectScale n e) (tr : ReadTree A B q.tree.config)
    (caps : TableLaw tr q.tree.threeFine) (laws : ColumnLaws I L) :
    ∃ t ∈ Ico (firstTrial n) (trialLimit n),
      t*flagAvg e.span.rate (tr.nextFee t) ≤ 40*e.base.caps.read/(e.span.rate*log n) ∧
      ∃ ξ, Good q.tree L tr.openSites ξ ∧ tr.costAt t ξ ≤ tr.price t ∧
        tr.price t ≤ e.base.caps.read*e.span.excess+q.tree.selectionError := by
  classical
  have m := fixedBelow q.tree.raised L (raisedEncounter q.tree.raised laws B.small)
  have bad := badMassBound q.tree L m tr.openSites tr.siteCount
  obtain ⟨t,ht,cut⟩ := harmonicCut q (fun i => flagAvg e.span.rate (tr.nextFee i))
    (fun i _ => sum_nonneg fun ξ _ => mul_nonneg (flagNonneg e ξ) (tr.chargesNonneg ξ i).2)
    (tr.jointFees caps)
  have hu := (mem_Ico.mp ht).2
  have lower : ∀ ξ ∈ univ, -e.base.caps.read ≤ tr.costAt t ξ := by
    intro ξ _
    obtain ⟨ha,hb⟩ := tr.chargesNonneg ξ t
    have g : 0 ≤ (1+3/(e.span.L:ℝ))*tr.skipTotal t ξ := by positivity
    have h : 0 ≤ √(log n)*(t*tr.nextFee t ξ) := by positivity
    unfold costAt selectionCost
    linarith [tr.readBudget caps ξ t hu.le]
  obtain ⟨ξ,_,good,f⟩ := selectGood univ (bernWeight e.span.rate)
    (tr.costAt t) (Good q.tree L tr.openSites) (fun i _ => flagNonneg e i)
    (flagMass _ n) lower (q:=badMass q.tree L tr.openSites) rfl
    (bad.trans_lt (by linarith [q.mass.2]))
  exact ⟨t,ht,cut,ξ,good,f,priceUpper q tr caps hu bad cut⟩

end ReadTree
