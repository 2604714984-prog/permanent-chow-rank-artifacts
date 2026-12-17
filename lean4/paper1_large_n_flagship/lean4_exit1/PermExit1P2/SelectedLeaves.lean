module

public import PermExit1P2.LeafPrice

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex
open Starting Quad

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {v : Cursor K n A.s}
    {z : EndPlan src} {a : QuadScale n z} {η : Flags n} {t : ℕ}
    {tree : ReadTree A B a.sel.tree.config}

def sizeRate (z : EndPlan src) := 2/z.quadratic.c₃

def atTime (a : QuadScale n z) (t : ℕ) := a.sel.tree.opening.data.T+t

def Leaf (tree : ReadTree A B a.sel.tree.config) (η : Flags n) (t : ℕ)
    (v : Cursor K n A.s) (H : Flags n) :=
  H ⊆ v.Rᶜ ∧ z.quadratic.c₃*H.card ≤ 2*v.R.card ∧ H.card ≤ a.hMax ∧
    let U := v.Rᶜ \ H
    let V := retain (clean A.J v.R) U
    n ≤ U.card+a.T+a.hMax ∧ n ≤ 2*U.card ∧ ranks V U z ∧
      target V U z.quadratic.γ ∧ PatternLift tree η t v H

theorem selected (a : QuadScale n z) (tree : ReadTree A B a.sel.tree.config)
    (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    (nested : Nested L A.J) (sq : SquareProduct I)
    (three : TableLaw tree a.sel.tree.threeFine) (long : TableLaw tree a.sel.tree.longFine)
    (good : Good a.sel.tree L tree.openSites η) (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (score : tree.costAt t η ≤ z.base.caps.read*z.span.excess+a.sel.tree.selectionError) :
    let k := atTime a t
    let w := tree.flow η
    ∃ F : Flags n → Flags n, (∀ W, Leaf (a:=a) tree η k (w.follow W k) (F W)) ∧
      fixedMean univ (fun W => loss (w.follow W k) (F W)) A.s ≤
        allowance a (tree.skipTotal t η+setEnvelope z (sizeRate z) n) := by
  intro k w
  have hu : k ≤ a.T := Nat.add_le_add_left (mem_Ico.mp ht).2.le _
  have pick (W : Flags n) : ∃ H, Leaf (a:=a) tree η k (w.follow W k) H :=
    finalQuad40 a tree cols nested sq η k hu _ (w.followReached W k)
  choose F hF using pick
  have p := cThreePos z
  have ok : LeafSets w k (sizeRate z) F := by
    intro W _
    refine ⟨(hF W).1,?_⟩
    have tm := (w.reachedTime (by simp [w,ReadTree.flow,ReadTree.root]) (w.followReached W k)).2
    have e : ((w.follow W k).R.card:ℝ) ≤ k := by exact_mod_cast (show _ ≤ k from (Nat.le_add_right _ _).trans tm)
    rw [sizeRate,div_mul_eq_mul_div,le_div_iff₀ p]
    linarith only [e,(hF W).2.1]
  have h := setsBound a.sel tree three laws good ht score (by unfold sizeRate;positivity : 0 < sizeRate z)
  have y : subsetMean w k F ≤ tree.skipTotal t η+setEnvelope z (sizeRate z) n :=
    (h.2 F ok).trans (add_le_add le_rfl h.1.2)
  refine ⟨F,hF,(averaged cols laws alg f good hu long F
    (fun W _ => ⟨(hF W).1,(hF W).2.2.1⟩)).trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left y (by unfold unitCost;positivity)) le_rfl) (priceNonneg a).1)
