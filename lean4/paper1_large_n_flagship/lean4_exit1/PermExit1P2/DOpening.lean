module

public import PermExit1P2.DFine
public import PermExit1P2.LinkLeaves

@[expose] public section
noncomputable section
namespace Perm86.P2
open Finset Module Submodule Initial Real
universe u
variable {src : P2NumericInterface} {n b : ℕ} {K : Type u} [Field K] [CharZero K]
    {L : Parent K n} {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
    {B : StrictMax A} {p : NumericPlan src}

theorem Link.openingAt (a : LocalNumeric p n) (u : Link.prepared.{u} a)
    (price : Bill.finePaid a.all.quad.sel.tree.threeFine)
    (tree : ReadTree A B a.all.quad.sel.tree.config)
    (bd : Tiny.Board A (smallSpan n)) (al : Tiny.AlgebraLaws A) (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Starting.Rings K) (f : ∀ j, Tiny.coefficients I j)
    (nested : Quad.Nested L A.J) (prod : Tall.Product I) (g : Tall.Grading I)
    (odd : g.OddInput src A) (η : Flags n) :
    (∃ i, (tree.flow η).act tree.root = .read i ∧ p.end.base.caps.bias ≤ tree.root.delta i 0) ∧
      0 < p.end.base.caps.bias ∧ p.end.base.caps.read = 2*p.end.base.caps.K/3 ∧
      (tree.flow η).mean a.all.quad.sel.tree.opening.data.T Starting.mass ≤ p.end.span.ζ := by
  let r := a.all.quad.sel.tree
  have three := Link.fineAt le_rfl r.threeFine price u.2.1 r.raised B bd al cols laws alg f nested prod g odd
  exact Starting.openingFromThree tree cols laws f alg u.2.2.2.2.1 u.2.2.2.2.2.1 three η

end Perm86.P2
