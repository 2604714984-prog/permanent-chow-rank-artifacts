module

public import PermExit1P2.DReturn

@[expose] public section
noncomputable section
namespace Perm86.P2
open Finset Module Submodule Initial Real
universe u
variable {src : P2NumericInterface} {n b : ℕ} {K : Type u} [Field K] [CharZero K]
    {L : Parent K n} {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
    {B : StrictMax A} {p : NumericPlan (Physical.withTrace src)}

open Ending

theorem Link.realized (a : LocalNumeric p n) (u : Link.certified.{u} a)
    (tree : ReadTree A B a.all.quad.sel.tree.config)
    (bd : Tiny.Board A (smallSpan n)) (al : Tiny.AlgebraLaws A) (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Starting.Rings K) (f : ∀ j, Tiny.coefficients I j)
    (nested : Quad.Nested L A.J) (prod : Tall.Product I) (g : Tall.Grading I)
    (odd : g.OddInput (Physical.withTrace src) A) :
    ∃ t ∈ Ico (firstTrial n) (trialLimit n), ∃ η,
      Good a.all.quad.sel.tree L tree.openSites η ∧
      tree.costAt t η ≤ p.end.base.caps.read*p.end.span.excess+a.all.quad.sel.tree.selectionError ∧
      ∃ F : Cursor K n A.s → Flags n,
        (∀ v, (tree.flow η).reached (atTime a.all.quad t) v →
          Leaf (a:=a.all.quad) tree η (atTime a.all.quad t) v (F v)) ∧ Returned a.all tree η t F := by
  classical
  have q := (Link.tables a u tree bd al cols laws alg f nested prod g odd).1
  obtain ⟨t,ht,_,η,good,h,h',_⟩ := part2_5 a.all.quad.sel tree q cols laws
  let k := atTime a.all.quad t
  have time : k ≤ a.all.quad.T := Nat.add_le_add_left (mem_Ico.mp ht).2.le _
  have pick (v : Cursor K n A.s) : ∃ H, (tree.flow η).reached k v →
      Leaf (a:=a.all.quad) tree η k v H := by
    by_cases hv : (tree.flow η).reached k v
    · obtain ⟨H,s⟩ := finalQuad40 a.all.quad tree cols nested (fun j => prod 2 j) η k time v hv
      exact ⟨H,fun _ => s⟩
    exact ⟨∅,fun h => (hv h).elim⟩
  choose F hF using pick
  exact ⟨t,ht,η,good,h.trans h',F,hF,Link.returnAt a u tree bd al cols laws alg f nested prod g odd
    good ht (h.trans h') F hF⟩

/-- The selection, the two table bounds, the pattern family and all
    numeric projections are produced before applying the final comparison. -/
theorem Link.noStrict (a : LocalNumeric p n) (u : Link.certified.{u} a)
    (bd : Tiny.Board A (smallSpan n)) (al : Tiny.AlgebraLaws A) (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Starting.Rings K) (f : ∀ j, Tiny.coefficients I j)
    (nested : Quad.Nested L A.J) (prod : Tall.Product I) (g : Tall.Grading I)
    (odd : g.OddInput (Physical.withTrace src) A) :
    IsEmpty (StrictMax A) := by
  refine ⟨fun B => ?_⟩
  let tree := ReadTree.canonical A B a.all.quad.sel.tree.config
  obtain ⟨t,_,η,_,score,_,_,ret⟩ := Link.realized a u tree bd al cols laws alg f nested prod g odd
  have pos := (tree.chargesNonneg η t).2
  have z := returnContradiction a (y:=density B.Y.Y) (z:=density (A.image B.Y.Y))
    (A:=tree.readTotal t η) (S:=tree.skipTotal t η) (next:=√(log n)*(t*tree.nextFee t η))
    (by linarith only [B.tinyStart.2.1]) (by positivity) score ret.2.2.2.2
  exact (Tall.strictDifference B).not_gt z

/-- A single choice before the field, covering both head regimes. -/
theorem Link.jointApplication :
    ∃ plan : NumericPlan (Physical.withTrace (Bill.johnsonSource DMix.seed)),
      ∃ N ≥ plan.N, ∀ n ≥ N, ∃ a : LocalNumeric plan n,
      ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n) (I : P2BridgeInterface K n)
        (n2 : 2 ≤ n) (A : LocalInput I L n2),
        ColumnLaws I L → P2SliceInterface A → Starting.Rings K → (∀ j, Tiny.coefficients I j) →
        Quad.Nested L A.J → Tall.Product I → ∀ g : Tall.Grading I, g.OddInput DMix.seed A →
        (Test2 L → SmallAll A) ∧ (¬Test2 L →
          density A.Y_in-a.coarse.caps.big*log n/n ≤ density (A.image A.Y_in) ∧
          (Tiny.Board A (smallSpan n) → Tiny.AlgebraLaws A →
            A.B < power n (-1) 8 → density A.Y_in ≤ 3/4 →
            (1+(n:ℝ)^(-2:ℤ))*density A.Y_in-density (A.image A.Y_in) ≤ A.B/(n:ℝ)^2)) := by
  obtain ⟨plan,N,hN,h⟩ := Link.certifiedPlan.{u}
  refine ⟨plan,N,hN,fun n hn => ?_⟩
  obtain ⟨a,u⟩ := h n hn
  refine ⟨a,?_⟩
  intro K _ _ L I n2 A cols laws alg f nested prod g odd
  obtain ⟨yes,no⟩ := Link.coarseAt a u.1 u.2.2.2.1 A cols laws alg f nested prod g odd
  refine ⟨yes,fun fail => ⟨no fail,?_⟩⟩
  intro bd al sm cap
  obtain ⟨Y,_⟩ := maximizer A ((n:ℝ)^(-2:ℤ))
  have h₀ := Link.noStrict a u bd al cols laws alg f nested prod g odd
  exact (Y.optimal A.Y_in le_rfl).trans (le_of_not_gt
    (fun h => h₀.false ⟨fail,sm,cap,Y,h⟩))

end Perm86.P2
