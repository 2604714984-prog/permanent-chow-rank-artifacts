module

public import PermExit1P2.DOutLimit

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical

universe u
variable {K : Type u} [Field K] {n s : ℕ} {L : Parent K n} {src : P2NumericInterface}

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {z : EndPlan src} {r : ReturnScale n z}
    {η : Flags n} {t : ℕ} {tree : ReadTree A B r.quad.sel.tree.config}
    {v : Cursor K n A.s}

open Starting Quad Filter
open scoped Topology

def readyReturn (r : ReturnScale n z) :=
  paid r ∧ mesh n ≤ 1 ∧
    ∃ D, 0 < D ∧ windowPrice n z.quadratic.trace D ∧ finalPayment r (fineCost z D)

theorem returnEventually (p : NumericPlan src)
    (h : rate p.end < (p.at p.N le_rfl).C_ret) :
    ∀ᶠ n : ℕ in atTop, ∀ h : p.N ≤ n, readyReturn (p.at n h) := by
  obtain ⟨D,hd,a⟩ := Bill.leaf p.end.quadratic.trace p.end.trace.2.2
  filter_upwards [payEventually p h,meshLimit.eventually (gt_mem_nhds zero_lt_one),
    a,paymentEventually p (fineCost p.end D)] with n v m y e hn
  exact ⟨v hn,m.le,D,hd,y,e hn⟩

theorem returnedDensity (price : src.tracePair = Physical.price)
    (ready : readyReturn r) (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j) (sq : SquareProduct I)
    (three : TableLaw tree r.quad.sel.tree.threeFine)
    (good : Good r.quad.sel.tree L tree.openSites η) (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (score : tree.costAt t η ≤ z.base.caps.read*z.span.excess+r.quad.sel.tree.selectionError)
    (root : ∃ i, (tree.flow η).act tree.root = .read i ∧ z.base.caps.bias ≤ tree.root.delta i 0)
    (early : (tree.flow η).mean r.quad.sel.tree.opening.data.T Starting.mass ≤ z.span.ζ)
    (F : Cursor K n A.s → Flags n)
    (leaves : ∀ v, (tree.flow η).reached (atTime r.quad t) v →
      Leaf (a:=r.quad) tree η (atTime r.quad t) v (F v))
    (bill : (tree.flow η).mean (atTime r.quad t) (fun v => debit v (F v)) ≤
      (2/n:ℝ)*unitCost z*tree.skipTotal t η+r.residual/n)
    (tail : (tree.flow η).mean (atTime r.quad t) (fun v => tailDebit v (F v)) ≤ r.exception) :
    2/(n:ℝ)*(z.base.caps.bias+tree.readTotal t η-unitCost z*tree.skipTotal t η-
      z.quadratic.cost*√z.span.ζ-r.residual) ≤ density (A.image B.Y.Y)-density B.Y.Y := by
  let w := tree.flow η
  let k := atTime r.quad t
  have u := (mem_Ico.mp ht).2.le
  have hk : k ≤ r.quad.T := Nat.add_le_add_left u _
  have live := tree.validFlow laws η (b:=3) (by omega) (by omega)
  obtain ⟨_,meshBound,D,hd,q,g⟩ := ready
  obtain ⟨E,hE,cost,cap⟩ :=
    exactTrace price cols laws alg f sq three good ht score meshBound hd q F leaves
  have a := z.trace.2.2
  have c := cap.trans (add_le_add (mul_le_mul_of_nonneg_left (lastMass live u early)
    (by positivity : 0 ≤ 4*z.quadratic.trace)) le_rfl)
  have d := (scoreBudget r.quad.sel tree three ht score).1
  apply finishAlgebra _ _ g d (readReturn live u three root) bill c tail
  let costs := fun v => debit v (F v)+E v+2*tailDebit v (F v)
  have comp := (outCompare live hk costs (fun v hv => add_nonneg
    (add_nonneg (le_max_right _ _) (hE v hv))
    (mul_nonneg (by norm_num) (tailPos _ _)))).2
  have line : w.mean k costs = w.mean k (fun v => debit v (F v))+w.mean k E+
      2*w.mean k (fun v => tailDebit v (F v)) := by
    unfold costs
    rw [Flow.plus,Flow.plus]
    congr 1
    simpa using w.linear k (fun v => tailDebit v (F v)) bottom 2 0
  have upper := comp.trans_eq (congrArg (fun x => (1+distortion r)*x) line)
  refine le_trans (sub_le_sub_left upper _) ?_
  rw [← outMinus]
  apply fromJoint live hk
  intro v Z h
  have lower : bottom v - debit v (F v) ≤ adjusted v (F v) :=
    sub_le_comm.mp (le_max_left _ _)
  unfold costs
  linarith only [cost v Z h,lower]
