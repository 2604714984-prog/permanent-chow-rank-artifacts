module

public import PermExit1P2.TinyBound
public import PermExit1P2.FourApply
public import PermExit1P2.AllScales

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] [CharZero K] {n s j : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n} {A : LocalInput I L n2} {B : StrictMax A}

namespace Tiny

variable {src : P2NumericInterface}

def used (t : TinyScale n) : Prop :=
  t.constants.lex=entropyRate ∧
  ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n) (I : P2BridgeInterface K n)
    (n2 : 2 ≤ n) (A : LocalInput I L n2) (B : StrictMax A), Board A (smallSpan n) →
    AlgebraLaws A → ColumnLaws I L → P2SliceInterface A → coefficients I (A.s+smallSpan n) →
    0 < density B.Y.Y ∧ A.B*(n:ℝ)^(-100:ℤ) ≤ 2*density B.Y.Y*(n:ℝ)^(-98:ℤ) ∧
    A.image (I.phi L (smallSpan n)) = I.phi L (smallSpan n+2) ∧
    log (1/density B.Y.Y) ≤ t.constants.logCap*√n*log n

theorem simultaneous (hj : JohnsonNumbers src) (C : ℝ) (hc : 0 < C)
    (x y E : ℕ → ℝ) (R : EndPlan src → ℝ) (hR : ∀ e, 1 ≤ R e ∧ quadPrice e ≤ R e) :
    ∃ p : NumericPlan src, Four.aligned p ∧
      (∀ n h, (p.at n h).C_ret = R p.end) ∧
      ∀ n h, ((p.end.base.three.fine n h).tiny.constants.lex = entropyRate) := by
  choose f hf using fun b (hb : 3 ≤ b) =>
    fixedUniform src hb hc entropyPositive.1 entropyPositive.2 (x b) (y b) (E b)
  obtain ⟨p,u,e,d⟩ := Four.alignedPlan f hj R hR
  refine ⟨p,u,d,?_⟩
  rw [e]
  exact fun n h => ((hf 3 le_rfl).1 n h).2.1

theorem simultaneousUse (hj : JohnsonNumbers src) (j : Four.Johnson src)
    (C : ℝ) (hc : 0 < C) (x y E : ℕ → ℝ) (R : EndPlan src → ℝ)
    (hR : ∀ e, 1 ≤ R e ∧ quadPrice e ≤ R e) :
    ∃ p : NumericPlan src, (∀ n h, (p.at n h).C_ret = R p.end) ∧
      (∀ n h, Four.applied.{u} (p.end.base.four n h)) ∧
      ∃ N ≥ p.N, ∀ n ≥ N, ∃ a : LocalNumeric p n,
        used.{u} a.all.quad.sel.tree.threeFine.tiny ∧
        Four.applied.{u} a.all.quad.sel.tree.opening.gap ∧
        appliesToTrees.{u} a.all.quad.sel ∧ appliesToLeaves.{u} a.all.quad := by
  obtain ⟨p,k,d,l⟩ := simultaneous hj C hc x y E R hR
  obtain ⟨b,c⟩ := Four.bothApplications.{u} j k
  obtain ⟨N,h,z⟩ := planApplication.{u} p
  obtain ⟨M,q⟩ := Filter.eventually_atTop.mp (prefixEventually 3 rate.1)
  refine ⟨p,d,b,max N M,by omega,fun n hn => ?_⟩
  obtain ⟨a,u,v,_⟩ := z n (by omega)
  have price : a.all.quad.sel.tree.threeFine.tiny.constants.lex=entropyRate := l n (p.end.base.large.trans (le_max_left _ _ |>.trans a.all.quad.sel.tree.time.2))
  refine ⟨a,⟨price,?_⟩,c n a.large,u,v⟩
  intro K _ _ L I n2 A B bd alg law sl f
  exact tiny16 B _ bd alg law sl f a.all.quad.sel.tree.raised (q n (by omega)) price

