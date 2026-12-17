module

public import PermExit1P2.OpenRoot
public import PermExit1P2.OpeningAverage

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

theorem openingMass (tree : ReadTree A B q.tree.config) (cols : ColumnLaws I L)
    (laws : P2SliceInterface A) (f : ∀ j, Tiny.coefficients I j) (algebra : Rings K)
    (u : Four.applied.{u} q.tree.opening.gap)
    (δ : pot A B.Y.Y 3 sam 0 ≤ q.tree.threeFine.caps.C*density B.Y.Y/n) (η : Flags n) :
    (tree.flow η).mean q.tree.opening.data.T mass ≤ z.span.ζ := by
  let w := tree.flow η
  let a := q.tree.opening
  have m := ((part2_1 A q.tree.raised cols).2.2 B.small).2.2.1
  have start := tree.startLower laws (q.allOpen L m ∅ (by simp)) (b:=3) (by omega) (by omega)
  have live := tree.validFlow laws η (b:=3) (by omega) (by omega)
  have cap := capOfDelta tree q.tree.threeFine δ
  have budget := live.budget start (by omega) q.tree.threeFine.driftBound.1 cap q.tree.discount.1
  have ht : a.data.T ≤ q.tree.T := Nat.le_add_right _ _
  apply openingEstimate a (fun i => w.mean i w.pay) (fun i => w.mean i mass)
  · have y := (budget _ ht).2
    push_cast at y
    exact (y.trans_eq q.tree.readCost).trans ((le_max_right _ _).trans a.constants)
  · intro j hj
    apply middleAt cols laws f algebra u hj
    have y := (budget j (hj.le.trans ht)).1
    push_cast at y
    rw [(sameConstants q.tree).1] at y
    exact y.trans (div_le_div_of_nonneg_right
      (by linarith only [(le_max_left _ _).trans a.constants]) (by positivity))
  exact massDecreases tree cols laws η

theorem openingFromThree (tree : ReadTree A B q.tree.config) (cols : ColumnLaws I L)
    (laws : P2SliceInterface A) (f : ∀ j, Tiny.coefficients I j) (algebra : Rings K)
    (u : Four.applied.{u} q.tree.opening.gap)
    (r : Four.applied.{u} (z.base.four n ((le_max_left _ _).trans q.tree.time.2)))
    (three : pot A B.Y.Y 3 sam 0 ≤ q.tree.threeFine.caps.C*density B.Y.Y/n ∧
       ((3:ℕ)=3 → exp (-q.tree.threeFine.root) ≤ density B.Y.Y)) (η : Flags n) :
    (∃ i, (tree.flow η).act tree.root = .read i ∧ z.base.caps.bias ≤ tree.root.delta i 0) ∧
    0 < z.base.caps.bias ∧ z.base.caps.read = 2*z.base.caps.K/3 ∧
    (tree.flow η).mean q.tree.opening.data.T mass ≤ z.span.ζ := by
  have hn : z.base.N ≤ n := (le_max_left _ _).trans q.tree.time.2
  obtain ⟨_,pos,price⟩ := z.base.uniform n hn
  refine ⟨?_,pos,z.base.read.1,openingMass tree cols laws f algebra u three.1 η⟩
  have g := capOfDelta tree q.tree.threeFine three.1
  unfold Cursor.shifted at g
  rw [(sameConstants q.tree).1] at g
  have k : tree.root.gap 3 ≤ z.base.caps.K/n :=
    le_trans (le_add_of_nonneg_right (by positivity)) g
  have l := three.2 rfl
  rw [(sameConstants q.tree).2] at l
  have e : z.base.caps.density ≤ tree.root.level 0 ∧ tree.root.level 0 ≤ 1-z.base.caps.density := by
    rw [startLevel]
    change z.base.caps.density ≤ density B.Y.Y ∧ density B.Y.Y ≤ _
    obtain ⟨a,b⟩ := le_min_iff.mp z.base.root.2.2.2
    exact ⟨b.trans l,by linarith [B.tinyStart.2.1]⟩
  obtain ⟨i,h,d⟩ := winner cols laws f algebra
    (show (tree.flow η).reached 0 tree.root from rfl) q.tree.opening.length.1 _ r k e
  exact ⟨i,h,price.trans d⟩
