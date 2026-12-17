module

public import PermExit1P2.CrossPlan
public import PermExit1P2.LeafAverage

@[expose] public section
noncomputable section
namespace Perm86.P2.Link
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Tall Initial Filter
open scoped Topology

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {p : NumericPlan src}

open Starting Ending

theorem branches (a : LocalNumeric p n) (u : prepared.{u} a)
    (tree : ReadTree A B a.all.quad.sel.tree.config)
    (cols : ColumnLaws I L) (laws : P2SliceInterface A) (alg : Rings K)
    (f : ∀ j, Tiny.coefficients I j) (nested : Quad.Nested L A.J) (sq : Quad.SquareProduct I)
    (three : pot A B.Y.Y 3 sam 0 ≤ a.all.quad.sel.tree.threeFine.caps.C*density B.Y.Y/n ∧
      ((3:ℕ)=3 → exp (-a.all.quad.sel.tree.threeFine.root) ≤ density B.Y.Y))
    (long : pot A B.Y.Y (p.end.span.L+3) sam 0 ≤
      a.all.quad.sel.tree.longFine.caps.C*density B.Y.Y/n) :
    let z := p.end
    let r := a.all.quad.sel.tree
    ∃ t ∈ Ico (firstTrial n) (trialLimit n), ∃ η,
      let w := tree.flow η
      let k := atTime a.all.quad t
      Good r L tree.openSites η ∧ tree.costAt t η ≤ z.base.caps.read*z.span.excess+r.selectionError ∧
      (∃ i, w.act tree.root = .read i ∧ z.base.caps.bias ≤ tree.root.delta i 0) ∧
      0 < z.base.caps.bias ∧ z.base.caps.read = 2*z.base.caps.K/3 ∧
      w.mean r.opening.data.T Starting.mass ≤ z.span.ζ ∧
      ∃ F : Flags n → Flags n, (∀ W, Leaf (a:=a.all.quad) tree η k (w.follow W k) (F W)) ∧
        fixedMean univ (fun W => Ending.loss (w.follow W k) (F W)) A.s ≤
          (2/n:ℝ)*unitCost z*tree.skipTotal t η+a.all.residual/n ∧
        fixedMean univ (fun W => stopped (w.follow W k)) A.s+
          fixedMean univ (fun W => Ending.extra (w.follow W k) (F W)) A.s ≤ a.all.exception := by
  intro z r
  have l := capOfDelta tree r.longFine long
  have m := capOfDelta tree r.threeFine three.1
  have c := (part2_4 r tree cols laws 3 (.inl rfl) m (fun _ => l)).2.2.1 rfl
  have d := (part2_4 r tree cols laws (z.span.L+3) (.inr rfl) m (fun _ => l)).2.2.2 rfl
  obtain ⟨t,ht,_,η,good,g,h,_⟩ := part2_5 a.all.quad.sel tree c cols laws
  obtain ⟨_,_,_,_,y,v,_,_,j⟩ := u
  obtain ⟨b,i,w,k⟩ := openingFromThree tree cols laws f alg y v three η
  exact ⟨t,ht,η,good,g.trans h,b,i,w,k,
    averageAndTail cols laws alg f nested sq j c d good ht (g.trans h)⟩
