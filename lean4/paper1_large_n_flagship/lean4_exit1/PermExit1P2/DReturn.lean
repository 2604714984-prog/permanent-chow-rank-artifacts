module

public import PermExit1P2.DOpening
public import PermExit1P2.DCoarse
public import PermExit1P2.DMixNumeric
public import PermExit1P2.DModelComplete
public import PermExit1P2.DOutReturn

@[expose] public section
noncomputable section
namespace Perm86.P2
open Finset Module Submodule Initial Real
universe u
variable {src : P2NumericInterface} {n b : ℕ} {K : Type u} [Field K] [CharZero K]
    {L : Parent K n} {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
    {B : StrictMax A} {p : NumericPlan (Physical.withTrace src)}

open Ending

def Link.certified (a : LocalNumeric p n) :=
  Link.prepared.{u} a ∧ Bill.finePaid a.all.quad.sel.tree.threeFine ∧
  Bill.finePaid a.all.quad.sel.tree.longFine ∧ Bill.coarsePaid a.coarse ∧ readyReturn a.all

theorem Link.certifiedPlan :
    ∃ p : NumericPlan (Physical.withTrace (Bill.johnsonSource DMix.seed)),
      ∃ N ≥ p.N, ∀ n ≥ N, ∃ a : LocalNumeric p n, Link.certified.{u} a := by
  obtain ⟨p,c,N,h,v⟩ := Bill.completePlan.{u} DMix.seed
  have pay : Ending.rate p.end < (p.at p.N le_rfl).C_ret := by
    rw [c]
    exact (lt_add_one _).trans_le (le_max_right _ _)
  obtain ⟨M,z⟩ := Filter.eventually_atTop.mp (Ending.returnEventually p pay)
  refine ⟨p,max N M,by omega,fun n hn => ?_⟩
  obtain ⟨a,q,x,y,k⟩ := v n (by omega)
  exact ⟨a,q,x,y,k,z n (by omega) a.large⟩

theorem Link.tables (a : LocalNumeric p n) (u : Link.certified.{u} a)
    (tree : ReadTree A B a.all.quad.sel.tree.config)
    (bd : Tiny.Board A (smallSpan n)) (al : Tiny.AlgebraLaws A) (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Starting.Rings K) (f : ∀ j, Tiny.coefficients I j)
    (nested : Quad.Nested L A.J) (prod : Tall.Product I) (g : Tall.Grading I)
    (odd : g.OddInput (Physical.withTrace src) A) :
    TableLaw tree a.all.quad.sel.tree.threeFine ∧ TableLaw tree a.all.quad.sel.tree.longFine := by
  let r := a.all.quad.sel.tree
  have small := Link.fineAt le_rfl r.threeFine u.2.1 u.1.2.1 r.raised B bd al cols laws alg f nested prod g odd
  have large := Link.fineAt (by omega) r.longFine u.2.2.1 u.1.2.2.1 r.raised B bd al cols laws alg f nested prod g odd
  have m := Starting.capOfDelta tree r.threeFine small.1
  have z := Starting.capOfDelta tree r.longFine large.1
  exact ⟨(part2_4 r tree cols laws 3 (.inl rfl) m (fun _ => z)).2.2.1 rfl,
    (part2_4 r tree cols laws (p.end.span.L+3) (.inr rfl) m (fun _ => z)).2.2.2 rfl⟩

theorem Link.returnAt (a : LocalNumeric p n) (u : Link.certified.{u} a)
    (tree : ReadTree A B a.all.quad.sel.tree.config)
    (bd : Tiny.Board A (smallSpan n)) (al : Tiny.AlgebraLaws A) (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Starting.Rings K) (f : ∀ j, Tiny.coefficients I j)
    (nested : Quad.Nested L A.J) (prod : Tall.Product I) (g : Tall.Grading I)
    (odd : g.OddInput (Physical.withTrace src) A)
    {η : Flags n} {t : ℕ} (good : Good a.all.quad.sel.tree L tree.openSites η)
    (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (score : tree.costAt t η ≤ p.end.base.caps.read*p.end.span.excess+a.all.quad.sel.tree.selectionError)
    (F : Cursor K n A.s → Flags n)
    (leaves : ∀ v, (tree.flow η).reached (atTime a.all.quad t) v →
      Leaf (a:=a.all.quad) tree η (atTime a.all.quad t) v (F v)) :
    Returned a.all tree η t F := by
  obtain ⟨x,y⟩ := Link.tables a u tree bd al cols laws alg f nested prod g odd
  obtain ⟨i,_,_,h⟩ := Link.openingAt a u.1 u.2.1 tree bd al cols laws alg f nested prod g odd η
  exact returnFromOpening a.all u.2.2.2.2 tree cols laws alg f
    (fun s => prod 2 s) x y good ht score i h F leaves

end Perm86.P2
