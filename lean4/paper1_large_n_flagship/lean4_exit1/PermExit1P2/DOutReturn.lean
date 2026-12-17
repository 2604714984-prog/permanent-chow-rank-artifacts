module

public import PermExit1P2.DOutFinal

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

open Starting Quad

def Returned (r : ReturnScale n z) (tree : ReadTree A B r.quad.sel.tree.config)
    (η : Flags n) (t : ℕ) (F : Cursor K n A.s → Flags n) :=
  let w := tree.flow η
  let k := atTime r.quad t
  (∀ a : ℕ → Bool,
    let p := w.likelihood a k 0
    let q := w.likelihood a k 2
    0 ≤ p ∧ (p = 0 → q = 0) ∧
      (0 < p → 0 < q ∧ 1-8*k/(n:ℝ) ≤ q/p ∧ q/p ≤ 1+16*k/(n:ℝ))) ∧
  fixedMean univ (fun W =>
    let v := w.follow W k
    v.level 0-(∑ U ∈ (F v).powerset, pWeight v.m (v.occupation+2) (F v).card U.card *
      inD v (F v) U)) A.s ≤ (2/n:ℝ)*unitCost z*tree.skipTotal t η+r.residual/n ∧
  fixedMean univ (fun W =>
    let v := w.follow W k
    max (readFailure (power n 2 3) v) (leafFailure (power n 2 3) F v W)) A.s ≤ r.exception ∧
  (∀ j ≤ k, ∀ v, w.reached j v → ∀ i, w.act v = .read i →
    mixMean (((v.occupation:ℝ)+2)/v.m) ((w.child v true).level 0) ((w.child v false).level 0) =
      v.level 0+2*v.delta i 0/v.m) ∧
  2/(n:ℝ)*(z.base.caps.bias+tree.readTotal t η-unitCost z*tree.skipTotal t η-
    z.quadratic.cost*√z.span.ζ-r.residual) ≤ density (A.image B.Y.Y)-density B.Y.Y

theorem returnFromOpening {z : EndPlan (Physical.withTrace src)} (r : ReturnScale n z)
    (ready : readyReturn r) (tree : ReadTree A B r.quad.sel.tree.config)
    (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j) (sq : SquareProduct I)
    (three : TableLaw tree r.quad.sel.tree.threeFine)
    (long : TableLaw tree r.quad.sel.tree.longFine)
    {η : Flags n} {t : ℕ}
    (good : Good r.quad.sel.tree L tree.openSites η) (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (score : tree.costAt t η ≤ z.base.caps.read*z.span.excess+r.quad.sel.tree.selectionError)
    (root : ∃ i, (tree.flow η).act tree.root = .read i ∧ z.base.caps.bias ≤ tree.root.delta i 0)
    (early : (tree.flow η).mean r.quad.sel.tree.opening.data.T Starting.mass ≤ z.span.ζ)
    (F : Cursor K n A.s → Flags n)
    (leaves : ∀ v, (tree.flow η).reached (atTime r.quad t) v →
      Leaf (a:=r.quad) tree η (atTime r.quad t) v (F v)) :
    Returned r tree η t F := by
  let k := atTime r.quad t
  let w := tree.flow η
  have hk : k ≤ r.quad.T := Nat.add_le_add_left (mem_Ico.mp ht).2.le _
  have live := tree.validFlow laws η (b:=3) (by omega) (by omega)
  obtain ⟨bill,tail⟩ := charged cols laws alg f ready.1 three long good ht score F leaves
  refine ⟨fun a => actualRatio r tree η a k hk,?_,
    terminalException r tree laws η k hk F (fun v hv => ⟨(leaves v hv).1,(leaves v hv).2.2.1⟩),
    fun j hj v hv i hi => actualOutput hv (hj.trans hk) hi,
    returnedDensity rfl ready cols laws alg f sq three good ht score root early F leaves bill tail⟩
  refine le_trans ?_ bill
  rw [← tree.answerLaw η live k hk]
  apply fixedOrder
  intro W _
  let y := w.follow W k
  have hv := w.followReached W k
  have hc : (F y).card ≤ r.quad.hMax := (leaves _ hv).2.2.1
  obtain ⟨a,b,_⟩ := r.quad.room _ _ (actualRoom hv hk).1
  change r.quad.hMax+2 ≤ y.occupation at a
  change r.quad.hMax+2+y.occupation ≤ y.m at b
  change y.level 0 - (∑ U ∈ (F y).powerset, pWeight y.m (y.occupation+2) (F y).card U.card *
      inD y (F y) U) ≤ debit y (F y)
  rw [adjustedNorm y (F y) (by omega) (by omega)]
  exact le_max_left _ _
