import PermExit1P2.GFine
import PermExit1P2.OpeningChain
import PermExit1P2.SelectPlan

/-! Lemma `lem:a-fixed-opening`. The three-step constants are chosen once.
For a smaller tolerance we keep those constants and rebuild the opening. -/

noncomputable section
namespace Paper1
open Perm86.P2 Real Finset Filter

universe u

private def tighterOpening {src : P2NumericInterface} (e : EndPlan src)
    (ζ : ℝ) (hζ : 0 < ζ) : EndPlan src where
  base := e.base
  quadratic := e.quadratic
  interior := e.interior
  trace := e.trace
  span := {e.span with ζ := min e.span.ζ ζ}
  order := ⟨e.order.1, e.order.2.1, e.order.2.2.1, lt_min e.order.2.2.2.1 hζ,
    (min_le_left _ _).trans e.order.2.2.2.2⟩
  loss := by
    have cost : 0 ≤ e.quadratic.cost := by linarith [e.trace.2.1, e.trace.2.2]
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (min_le_left _ ζ)) cost)) e.loss

private theorem pricedOpening {src : P2NumericInterface} (e : EndPlan src)
    (long : FixedDegreePlan src (e.span.L+3) (by omega)) (hj : JohnsonNumbers src) :
    ∃ (T : ℕ) (rates : RaisedRates), 1 ≤ T ∧
      ∀ᶠ n : ℕ in atTop, ∃ q : SelectScale n e,
        q.tree.opening.data.T = T ∧ q.tree.rates = rates ∧ Four.priced q.tree.opening.gap := by
  have paid : 0 < max (2*e.base.caps.K+10) e.base.caps.read :=
    e.base.read.2.trans_le (le_max_right _ _)
  have hprice : 0 < openingPrice e :=
    div_pos (mul_pos (by norm_num) paid) e.order.2.2.2.1
  have prices := Four.bounds hprice
  generalize hK : Four.edgeCap (sam/2) (openingPrice e) = K at prices
  generalize hD : Four.mixCap (sam/2) (openingPrice e) = D at prices
  obtain ⟨a,c,r,s,hk,hm,_,M,hM⟩ := selectUniform e long hj K D prices.1 prices.2
  obtain ⟨q₀,hq₀,_⟩ := hM M le_rfl
  have ht : 1 ≤ a.T := by rw [← hq₀.2.1]; exact q₀.tree.opening.length.1
  refine ⟨a.T,r,ht,eventually_atTop.mpr ⟨M,?_⟩⟩
  intro n hn
  obtain ⟨q,hq,_⟩ := hM n hn
  refine ⟨q,congrArg OpeningData.T hq.2.1,hq.2.2.2.1,?_⟩
  unfold Four.priced
  rw [hq.2.2.1,hq.2.2.2.2.2,hk,hm,hK,hD]
  exact ⟨le_rfl,le_rfl⟩

set_option maxHeartbeats 850000 in
/-- The bias is uniform even in the tolerance. After fixing the tolerance,
one length and one pair of rates work simultaneously for all large n,
all actual products, all strict maximizers and all flag tables. -/
theorem fixedOpening :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ζ : ℝ, 0 < ζ →
      ∃ (T : ℕ) (e : EndPlan Ground.source) (rates : RaisedRates), 1 ≤ T ∧
        ∀ᶠ n : ℕ in atTop, ∃ q : SelectScale n e,
          q.tree.opening.data.T = T ∧ q.tree.rates = rates ∧
          ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n) (n2 : 2 ≤ n)
            (A : LocalInput (Ground.bridge K n) L n2) (B : StrictMax A)
            (tree : ReadTree A B q.tree.config) (η : Flags n),
            (∃ i, (tree.flow η).act tree.root = .read i ∧ c₀ ≤ tree.root.delta i 0) ∧
            fixedMean univ (fun W => Starting.mass ((tree.flow η).follow W T)) A.s ≤ ζ := by
  have hj : JohnsonNumbers Ground.source := Bill.johnsonNumbers DMix.seed
  have john : Four.Johnson Ground.source := Bill.johnson DMix.seed
  obtain ⟨p,N,_,hp⟩ := part2_2.{u} 3 le_rfl
  obtain ⟨e₀,he₀,root⟩ := Four.rootPrice p hj
  refine ⟨e₀.base.caps.bias, (e₀.base.uniform _ le_rfl).2.1, ?_⟩
  intro ζ hζ
  let e := tighterOpening e₀ ζ hζ
  have htol : e.span.ζ ≤ ζ := min_le_right _ _
  obtain ⟨long,_⟩ := part2_2.{u} (e.span.L+3) (by omega)
  obtain ⟨T,r,ht,hM⟩ := pricedOpening e long hj
  refine ⟨T,e,r,ht,?_⟩
  filter_upwards [hM,eventually_ge_atTop N] with n hn hn'
  obtain ⟨q,hT,hq,pr⟩ := hn
  have hr := Four.usePrice.{u} john (root n ((le_max_left _ _).trans q.tree.time.2))
  obtain ⟨hnp,three⟩ := hp n hn'
  have fine : q.tree.threeFine = p.fine n hnp := by
    subst p
    rfl
  refine ⟨q,hT,hq,?_⟩
  intro K _ _ L n2 A B tree η
  have cols := Ground.columns L n2
  have laws := Ground.slices (A:=A) cols
  have h := Starting.openingFromThree tree cols laws (Ground.coefficients K n)
    (Ground.rings K) (Four.usePrice john pr) hr
    (by rw [fine]; exact three K L n2 A B) η
  have valid := tree.validFlow laws η (b:=3) (by omega) (by omega)
  refine ⟨h.1, ?_⟩
  rw [← hT]
  exact (tree.answerLaw η valid _ (Nat.le_add_right _ _) Starting.mass).trans_le
    (h.2.2.2.trans htol)

end Paper1
