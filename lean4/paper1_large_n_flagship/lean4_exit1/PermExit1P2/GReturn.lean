module

public import PermExit1P2.GCoarse

@[expose] public section
noncomputable section
namespace Perm86.P2
open Finset Module Submodule Initial Real
universe u
variable {n : ℕ} {K : Type u} [Field K] [CharZero K]
    {L : Parent K n} {n2 : 2 ≤ n}

open Ground Ending
variable {A : LocalInput (bridge K n) L n2} {B : StrictMax A}

theorem part2_6 (hn : start.{u} ≤ n)
    (tree : ReadTree A B (chosen n hn).all.quad.sel.tree.config)
    {η : Flags n} {t : ℕ} (good : Good (chosen n hn).all.quad.sel.tree L tree.openSites η)
    (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (score : tree.costAt t η ≤ plan.{u}.end.base.caps.read*plan.{u}.end.span.excess+
      (chosen n hn).all.quad.sel.tree.selectionError)
    (F : Cursor K n A.s → Flags n)
    (leaves : ∀ v, (tree.flow η).reached (atTime (chosen n hn).all.quad t) v →
      Leaf (a:=(chosen n hn).all.quad) tree η (atTime (chosen n hn).all.quad t) v (F v)) :
    Returned (chosen n hn).all tree η t F := by
  have c := columns L n2
  exact Link.returnAt (chosen n hn) (validChoice n hn) tree (board A _ (Ground.room hn))
    (laws A) c (slices c) (rings K) (coefficients K n) (nested L n2)
    (Ground.product K n) (grading K n) (odd A) good ht score F leaves

end Perm86.P2
