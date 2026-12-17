module

public import PermExit1P2.DFine

@[expose] public section
noncomputable section
namespace Perm86.P2
open Finset Module Submodule Initial Real
universe u
variable {src : P2NumericInterface} {n b : ℕ} {K : Type u} [Field K] [CharZero K]
    {L : Parent K n} {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
    {B : StrictMax A} {p : NumericPlan src}

theorem Link.coarseAt (a : LocalNumeric p n) (u : Link.prepared.{u} a)
    (price : Bill.coarsePaid a.coarse) (A : LocalInput I L n2)
    (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Starting.Rings K) (f : ∀ j, Tiny.coefficients I j)
    (nested : Quad.Nested L A.J) (prod : Tall.Product I) (g : Tall.Grading I)
    (odd : g.OddInput src A) :
    (Test2 L → SmallAll A) ∧ (¬Test2 L →
      density A.Y_in-a.coarse.caps.big*log n/n ≤ density (A.image A.Y_in)) := by
  obtain ⟨yes,no⟩ := Link.coarseStart a u A cols laws nested prod g odd
  refine ⟨yes,fun fail => ?_⟩
  obtain ⟨Y,d,hd,Z,t,r,H,cert,_,nn,gap⟩ := no fail
  let m := a.coarse
  have q := price.2 d hd
  have y : density Y.Y ≤ 1 := by
    apply (div_le_one (by exact_mod_cast Nat.choose_pos (show A.s ≤ n by have := A.valid.1;omega)
      : (0:ℝ) < n.choose A.s)).mpr
    exact layerCap _
  have hl : 1 ≤ log n := by linarith only [a.all.quad.sel.tree.raised.logHuge]
  have ho : log n ≤ (coarseOrder n:ℝ) := by
    unfold coarseOrder
    push_cast
    linarith only [hl,Nat.le_ceil (log n)]
  have tail := DMix.bad_coarse (Y:=Y.Y) m laws cert.2.2.2.2.1 cert.2.1.le
  have pay := Physical.paidBy cert q (price.1 d hd).1.1 cols laws alg f prod y zero_lt_one
    ⟨m.mode,ho,m.trace.2.2.2.1⟩ tail
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ready,_⟩ := cert
  exact DMix.coarsePay (m:=m) (hd:=hd) q n2 hl ready.time.2.1
    ((m.high d hd).room _ A.valid.2).2.1.le nn gap pay

end Perm86.P2
