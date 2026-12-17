module

public import PermExit1.MergeNumeric

set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Perm86.Merge.W
open PermExit1P3 P2.Ground Real Finset
universe u

def anchor := (plan.{u}.at plan.{u}.N le_rfl).quad.sel.tree.opening

def trees : TreeSpec (chooseEnd four.{u} tracePlan).val where
  opening := anchor.{u}.data.T
  op := anchor.{u}.length.1
  tree n t l r := ∃ h : start.{u} ≤ n,
    (chosen n h).all.quad.sel.tree.opening.data.T = t ∧ l.N ≤ n ∧
    r.raised < 1/2 ∧ (0 < r.rho) ∧ P2.Link.certified.{u} (chosen n h)
  ready l r := by
    refine ⟨max start.{u} l.N,fun n hn => ?_⟩
    obtain ⟨a,b⟩ := max_le_iff.mp hn
    exact ⟨a,congrArg P2.OpeningData.T
      (plan.{u}.uniform n (chosen n a).large).2.2.2.1,b,r.order.2.1,r.order.2.2.1,validChoice n a⟩

def selectFee (n : ℕ) :=
  if h : plan.{u}.N ≤ n then (plan.{u}.at n h).quad.sel.tree.selectionError else 0
def returnFee (n : ℕ) :=
  if h : plan.{u}.N ≤ n then (plan.{u}.at n h).residual else 0

theorem partLimits (ε : ℝ) (he : 0 < ε) :
    ∃ N, ∀ n ≥ N, (0 ≤ selectFee.{u} n ∧ selectFee.{u} n < ε) ∧
      (0 ≤ returnFee.{u} n ∧ returnFee.{u} n < ε) := by
  obtain ⟨N,hN,t⟩ := plan.{u}.limit ε he
  refine ⟨N,fun n hn => ?_⟩
  let a := hN.trans hn
  let r := plan.{u}.at n a
  have y := (t n hn).2
  rw [P2.planError,dite_eq_left a] at y
  rw [selectFee,returnFee,dite_eq_left a,dite_eq_left a]
  have x := r.quad.sel.interval.2.1
  have b := (r.quad.sel.subsetCap _ (mem_Ico.mpr ⟨le_rfl,x⟩)).2.1
  have p : 0 < r.C_ret := lt_of_lt_of_le zero_lt_one r.positive.1
  have z : 0 < log n := by linarith [r.quad.sel.tree.raised.logHuge]
  have d : 0 ≤ r.residual := by
    unfold P2.ReturnScale.residual P2.ReturnScale.exception P2.tailCap P2.power
    positivity
  exact ⟨⟨b,lt_of_le_of_lt (le_add_of_nonneg_right d) y⟩,d,lt_of_le_of_lt (le_add_of_nonneg_left b) y⟩

def returns : ReturnSpec (scale5 _ rfl trees.{u}) where
  selection := selectFee.{u}
  residual := returnFee.{u}
  verified n s x y := ∃ h : start.{u} ≤ n, P2.Link.certified.{u} (chosen n h) ∧
    (chosen n h).all.quad.sel.tree.opening.data.T = anchor.{u}.data.T ∧
    s.long.N ≤ n ∧ x = (chosen n h).all.quad.sel.tree.selectionError ∧
    y = (chosen n h).all.residual ∧ x+y = plan.{u}.remainder n
  ready := by
    let q := scale5 _ rfl trees.{u}
    refine ⟨max q.N start.{u},le_max_left ..,fun n hn b => ?_⟩
    have a : start.{u} ≤ n := (max_le_iff.mp hn).2
    have p := (chosen n a).large
    refine ⟨a,validChoice n a,congrArg P2.OpeningData.T (plan.{u}.uniform n p).2.2.2.1,
      (q.same n b).2.2,dite_eq_left p,dite_eq_left p,?_⟩
    rw [selectFee,returnFee,P2.NumericPlan.remainder,P2.planError,dite_eq_left p,dite_eq_left p,dite_eq_left p]
  selectLimit ε he := by
    obtain ⟨N,h⟩ := partLimits.{u} ε he
    exact ⟨N,fun n hn => (h n hn).1⟩
  returnLimit ε he := by
    obtain ⟨N,h⟩ := partLimits.{u} ε he
    exact ⟨N,fun n hn => (h n hn).2⟩

def actualW : P3UpstreamInterface := ⟨fixed.{u},four.{u},tracePlan,trees.{u},returns.{u}⟩

end Perm86.Merge.W
