module

public import PermExit1P2.OpeningWinner
public import PermExit1P2.Comparison

@[expose] public section
noncomputable section
namespace Perm86.P2.Starting
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {v : Cursor K n A.s}
    {z : EndPlan src} {q : SelectScale n z} {η : Flags n} {t : ℕ}
    {tree : ReadTree A B q.tree.config}

open Initial

theorem fromComparison (B : StrictMax A) (m : MomentScale src n b) (p : PrefixScale n b sam)
    (w : prefixRoom n 3 sam) {x : ℝ} (sample : SampleScale n x)
    (laws : P2SliceInterface A) (cols : ColumnLaws I L) (f : Tiny.coefficients I A.s)
    (price : b=3 → m.tiny.constants.lex=Tiny.entropyRate)
    (comp : pot A B.Y.Y b sam 0+density B.Y.Y-density (A.image B.Y.Y) ≤
      (m.caps.err+1)*(density B.Y.Y/n)+momentRemainder m*pot A B.Y.Y b sam 0) :
    pot A B.Y.Y b sam 0 ≤ m.caps.C*density B.Y.Y/n ∧
      (b=3 → exp (-m.root) ≤ density B.Y.Y) := by
  apply relativeAbsorption m B.tinyStart.1 (firstPos p laws _) (Tall.strictDifference B) comp
  intro h
  rw [price h]
  have e := Tall.rootEntropy B p m.tiny w sample laws cols f
  exact e.trans (add_le_add le_rfl (by linarith [div_nonneg B.tinyStart.1.le (Nat.cast_nonneg (α:=ℝ) n)]))

theorem layerEq (A : LocalInput I L n2) (B : StrictMax A) (b : ℕ) :
    powerPiece A B b = layers A B.Y.Y b := by
  induction b with
  | zero => rfl
  | succ j ih => rw [powerPiece,layers,ih]

theorem startLevel {cfg : TreeConfig n} (tree : ReadTree A B cfg) (j : ℕ) :
    tree.root.level j = density (layers A B.Y.Y j) := by
  simp [Cursor.level,ReadTree.root,Cursor.m,Cursor.occupation,tree.start,layerEq,density]

theorem capOfDelta {cfg : TreeConfig n} (tree : ReadTree A B cfg) (m : MomentScale src n b)
    (h : pot A B.Y.Y b sam 0 ≤ m.caps.C*density B.Y.Y/n) :
    tree.root.shifted b ≤ m.caps.K/n := by
  have t : 0 ≤ shift L b sam := mul_nonneg
    (by unfold costUnit;positivity) (totalPos _ _ _)
  rw [Tall.atRoot] at h
  have y : m.caps.C*density B.Y.Y ≤ m.caps.C := mul_le_of_le_one_right
    m.positive.2.2.1.le (by linarith [B.tinyStart.2.1])
  unfold Cursor.shifted Cursor.gap
  rw [startLevel,startLevel]
  change density (layers A B.Y.Y b)-density B.Y.Y+_ ≤ _
  apply le_trans (b:=m.caps.C*density B.Y.Y/n+(2*(b:ℝ)+4)/n) (by linarith only [h,t])
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith [m.positive.2.2.2.2.2]) (by positivity)

theorem sameConstants (r : TreeScale n z) :
    r.threeFine.caps.K=z.base.caps.K ∧ r.threeFine.root=z.base.caps.logRoot := by
  rw [z.base.root.1,z.base.logSource]
  unfold TreeScale.threeFine MomentScale.root
  rw [(z.base.three.uniform n z.base.three.N _ le_rfl).1,
      (z.base.three.uniform n z.base.three.N _ le_rfl).2.1]
  exact ⟨rfl,rfl⟩
