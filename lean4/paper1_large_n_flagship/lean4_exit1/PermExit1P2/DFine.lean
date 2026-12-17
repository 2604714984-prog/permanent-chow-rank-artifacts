module

public import PermExit1P2.DDeficit
public import PermExit1P2.DMixPay
public import PermExit1P2.DModelPlanAll

@[expose] public section
noncomputable section
namespace Perm86.P2
open Finset Module Submodule Initial Real
universe u
variable {src : P2NumericInterface} {n b : ℕ} {K : Type u} [Field K] [CharZero K]
    {L : Parent K n} {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
    {B : StrictMax A} {p : NumericPlan src}

set_option maxHeartbeats 1200000 in
theorem Link.fineAt (hb : 3 ≤ b) (m : MomentScale src n b)
    (price : Bill.finePaid m) (fit : ∀ d hd, Tall.usable (m.high d hd))
    {x : ℝ} (sample : SampleScale n x) (B : StrictMax A) (bd : Tiny.Board A (smallSpan n)) (al : Tiny.AlgebraLaws A)
    (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Starting.Rings K) (f : ∀ j, Tiny.coefficients I j)
    (nested : Quad.Nested L A.J) (prod : Tall.Product I) (g : Tall.Grading I)
    (odd : g.OddInput src A) :
    pot A B.Y.Y b sam 0 ≤ m.caps.C*density B.Y.Y/n ∧
      (b=3 → exp (-m.root) ≤ density B.Y.Y) := by
  obtain ⟨d,hd,Z,t,r,H,cert,empty,nn,gap⟩ := Link.fineStart B hb m fit sample cols laws nested prod g odd
  have q := price.2.2 d hd
  have w := q.2.2.2.2.2.1
  have y := B.tinyStart.1
  have y₁ : density B.Y.Y ≤ 1 := by linarith only [B.tinyStart.2.1]
  obtain ⟨l₁,l₂,l₃,_⟩ := Link.order B m bd al cols laws (f _) sample w price.1
  have tail := DMix.bad_fine B m bd al cols laws (f _) sample w price.1 price.2.1
    cert.2.2.2.2.1 cert.2.1.le
  have pay := Physical.paidBy cert q (fit d hd).1 cols laws alg f prod le_rfl y
    ⟨l₁,l₂,l₃⟩ tail
  rw [empty,card_empty,Nat.cast_zero] at pay
  exact DMix.finePay (m:=m) (hd:=hd) q price.1 y y₁ nn (Tall.strictDifference B) gap
    (Tall.rootEntropy B (m.high d hd).prefix m.tiny w sample laws cols (f _))
    (Link.largeOrder B m bd al cols laws f sample w price.1 q.2.2.2.2.1) l₃ pay

theorem Link.eachDegree (src : P2NumericInterface) (b : ℕ) (hb : 3 ≤ b) :
    ∃ plan : FixedDegreePlan src b hb, ∃ N ≥ plan.N, ∀ n ≥ N, ∃ hn : plan.N ≤ n,
      let m := plan.fine n hn
      ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n) (I : P2BridgeInterface K n)
        (n2 : 2 ≤ n) (A : LocalInput I L n2) (B : StrictMax A),
        Tiny.Board A (smallSpan n) → Tiny.AlgebraLaws A →
        ColumnLaws I L → P2SliceInterface A → Starting.Rings K → (∀ j, Tiny.coefficients I j) →
        Quad.Nested L A.J → Tall.Product I → ∀ g : Tall.Grading I, g.OddInput src A →
        pot A B.Y.Y b sam 0 ≤ m.caps.C*density B.Y.Y/n ∧
          (b=3 → exp (-m.root) ≤ density B.Y.Y) := by
  obtain ⟨plan,h,_⟩ := Bill.chargedPlans Bill.Allows Bill.allows src b hb
  obtain ⟨M,v⟩ := Filter.eventually_atTop.mp (prefixEventually b Tiny.rate.1)
  obtain ⟨_,_,N,k⟩ := sampleUniform Tiny.rate.1 (by linarith [Tiny.rate.2])
  refine ⟨plan,max plan.N (max M N),le_max_left _ _,fun n hn => ⟨by omega,?_⟩⟩
  intro m K _ _ L I n2 A B
  obtain ⟨s,_⟩ := k n (by omega)
  exact Link.fineAt hb m (h n _) (Link.fineUsable m (v n (by omega))) s B

end Perm86.P2
