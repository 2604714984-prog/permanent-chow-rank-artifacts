module

public import PermExit1P2.OpenRead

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

def Rings (F : Type u) [Field F] [CharZero F] : Prop :=
  (∀ m, ∃ J : P2BridgeInterface F m, (∀ j, Tiny.coefficients J j) ∧ P2DirectionInterface J) ∧
  (∀ m, ∀ X : Space F m 1, ∀ j, Neighbor X j)

theorem winner (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (f : ∀ j, Tiny.coefficients I j) (algebra : Rings K)
    (hv : (tree.flow η).reached t v) (ht : t < q.tree.opening.data.T)
    {x y : ℝ} (p : FourScale src n (sam/2) x y) (u : Four.applied.{u} p)
    (k : v.gap 3 ≤ y/n) (mid : x ≤ v.level 0 ∧ v.level 0 ≤ 1-x) :
    ∃ i, (tree.flow η).act v = .read i ∧ p.constants.gap ≤ v.delta i 0 := by
  have hu : t < q.tree.T := by unfold TreeScale.T;omega
  have l := (tree.timeInfo hv hu).2.1
  have l' : v.R.card ≤ q.tree.opening.data.T := by omega
  have r := q.tree.reserveSpan (b:=3) A.valid.2 (l:=v.R.card) (by omega)
    (card_le_card v.subset) (by omega)
  have h := r.2.2.1.le
  have z := nearOpening q.tree.opening A.valid.2 l' h
  have nm : n ≤ 2*v.m := by have := v.remaining;omega
  have mn : v.m ≤ 2*n := by have := v.remaining;omega
  obtain ⟨e⟩ := Labels.make v.R
  obtain ⟨J,g,d⟩ := algebra.1 v.m
  have room := (space p nm mn z).1.numbers
  have hk : 0 < ⌊sam/2*v.m⌋₊ := by omega
  have w := (e.average _ (Tiny.physicalRank cols laws) _).trans
    (halfDefect B cols q.tree.raised q.tree.opening l' _ hk rfl)
  obtain ⟨i,hi,c⟩ := siteAt p u e h (tree.common laws η hv) J f g d (algebra.2 _ _) nm mn z w k mid
  obtain ⟨hf,ha⟩ := openingRead cols hv ht
  refine ⟨_,ha,c.trans ((v.strategy hf).2.1 _ ?_)⟩
  simp [Cursor.free,noSkips cols hv ht.le,hi]
