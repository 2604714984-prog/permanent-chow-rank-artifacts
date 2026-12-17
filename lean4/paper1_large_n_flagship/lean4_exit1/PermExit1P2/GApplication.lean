module

public import PermExit1P2.GReturn

@[expose] public section
noncomputable section
namespace Perm86.P2
open Finset Module Submodule Initial Real
universe u
variable {n : ℕ} {K : Type u} [Field K] [CharZero K]
    {L : Parent K n} {n2 : 2 ≤ n}

open Ending
namespace Ground
variable {A : LocalInput (bridge K n) L n2} {B : StrictMax A}

/-- The selection and the family in the return theorem can be made
    simultaneously, for the very same plan and the same input. -/
theorem selection (hn : start.{u} ≤ n)
    (tree : ReadTree A B (chosen n hn).all.quad.sel.tree.config) :
    let a := chosen n hn
    ∃ t ∈ Ico (firstTrial n) (trialLimit n), ∃ η,
      Good a.all.quad.sel.tree L tree.openSites η ∧
      tree.costAt t η ≤ plan.{u}.end.base.caps.read*plan.{u}.end.span.excess+
        a.all.quad.sel.tree.selectionError ∧
      ∃ F : Cursor K n A.s → Flags n,
        (∀ v, (tree.flow η).reached (atTime a.all.quad t) v →
          Leaf (a:=a.all.quad) tree η (atTime a.all.quad t) v (F v)) ∧ Returned a.all tree η t F := by
  have c := columns L n2
  exact Link.realized (chosen n hn) (validChoice n hn) tree (board A _ (room hn))
    (laws A) c (slices c) (rings K) (coefficients K n) (nested L n2)
    (Ground.product K n) (grading K n) (odd A)

/-- The comparison is used downstream of selection, with no external physical
    or numerical data and no assumed tree or maximizer. -/
theorem application (hn : start.{u} ≤ n) (A : LocalInput (bridge K n) L n2) :
    (Test2 L → SmallAll A) ∧ (¬Test2 L →
      density A.Y_in-(chosen n hn).coarse.caps.big*log n/n ≤ density (A.image A.Y_in) ∧
      (A.B < power n (-1) 8 → density A.Y_in ≤ 3/4 →
        (1+(n:ℝ)^(-2:ℤ))*density A.Y_in-density (A.image A.Y_in) ≤ A.B/(n:ℝ)^2)) := by
  obtain ⟨yes,no⟩ := bigHead29 hn A
  refine ⟨yes,fun fail => ⟨no fail,?_⟩⟩
  intro sm cap
  obtain ⟨Y,_⟩ := maximizer A ((n:ℝ)^(-2:ℤ))
  refine (Y.optimal A.Y_in le_rfl).trans (le_of_not_gt ?_)
  intro h
  let B : StrictMax A := ⟨fail,sm,cap,Y,h⟩
  let a := chosen n hn
  let tree := ReadTree.canonical A B a.all.quad.sel.tree.config
  obtain ⟨t,_,η,_,score,_,_,ret⟩ := selection hn tree
  have pos := (tree.chargesNonneg η t).2
  have z := returnContradiction a (y:=density B.Y.Y) (z:=density (A.image B.Y.Y))
    (A:=tree.readTotal t η) (S:=tree.skipTotal t η) (next:=√(log n)*(t*tree.nextFee t η))
    (by linarith only [B.tinyStart.2.1]) (by positivity) score ret.2.2.2.2
  exact (Tall.strictDifference B).not_gt z

end Ground
end Perm86.P2
