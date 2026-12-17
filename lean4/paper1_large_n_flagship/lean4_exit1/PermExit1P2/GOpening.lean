module

public import PermExit1P2.GFine
public import PermExit1P2.DRun

@[expose] public section
noncomputable section
namespace Perm86.P2
open Finset Module Submodule Initial Real
universe u
variable {n : ℕ} {K : Type u} [Field K] [CharZero K]
    {L : Parent K n} {n2 : 2 ≤ n}

namespace Ground

/-- One choice shared by both branches, the opening, and the actual return. -/
def plan : NumericPlan Ground.source := Classical.choose Link.certifiedPlan.{u}

theorem available :
    ∃ N ≥ plan.{u}.N, ∀ n ≥ N, ∃ a : LocalNumeric plan.{u} n, Link.certified.{u} a :=
  Classical.choose_spec Link.certifiedPlan.{u}

def start := max 16 (Classical.choose available.{u})

theorem ready (n : ℕ) (hn : start.{u} ≤ n) :
    ∃ a : LocalNumeric plan.{u} n, Link.certified.{u} a :=
  (Classical.choose_spec available.{u}).2 n ((le_max_right _ _).trans hn)

def chosen (n : ℕ) (hn : start.{u} ≤ n) : LocalNumeric plan.{u} n :=
  Classical.choose (ready n hn)

theorem validChoice (n : ℕ) (hn : start.{u} ≤ n) :
    Link.certified.{u} (chosen n hn) :=
  Classical.choose_spec (ready n hn)

theorem room (hn : start.{u} ≤ n) : smallSpan n + 2 ≤ n :=
  spanRoom ((le_max_left _ _).trans hn)

end Ground

open Ground
variable {A : LocalInput (bridge K n) L n2} {B : StrictMax A}

theorem opening18 (hn : start.{u} ≤ n)
    (tree : ReadTree A B (chosen n hn).all.quad.sel.tree.config) (η : Flags n) :
    (∃ i, (tree.flow η).act tree.root = .read i ∧ plan.{u}.end.base.caps.bias ≤ tree.root.delta i 0) ∧
      0 < plan.{u}.end.base.caps.bias ∧ plan.{u}.end.base.caps.read = 2*plan.{u}.end.base.caps.K/3 ∧
      (tree.flow η).mean (chosen n hn).all.quad.sel.tree.opening.data.T Starting.mass ≤ plan.{u}.end.span.ζ := by
  have h := validChoice n hn
  have c := columns L n2
  exact Link.openingAt (chosen n hn) h.1 h.2.1 tree (board A _ (Ground.room hn)) (laws A) c (slices c)
    (rings K) (coefficients K n) (nested L n2) (Ground.product K n) (grading K n) (odd A) η

end Perm86.P2
