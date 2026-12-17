module

public import PermExit1P2.MassCarry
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

theorem middleAt (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (f : ∀ j, Tiny.coefficients I j) (algebra : Rings K)
    (u : Four.applied.{u} q.tree.opening.gap)
    (ht : t < q.tree.opening.data.T)
    (limit : (tree.flow η).mean t (fun v => |v.gap 3|) ≤ q.tree.opening.data.cap/n) :
    let w := tree.flow η
    let o := q.tree.opening
    w.mean t mass ≤ o.data.ξ+o.data.cap/o.data.C+w.mean t w.pay/o.gap.constants.gap := by
  intro w o
  have h := (tree.validFlow laws η (b:=3) (by omega) (by omega))
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have y := o.gap.args.2.2.2.2
  let a := fun v : Cursor K n A.s => |v.gap 3|
  refine (h.mono (by unfold TreeScale.T;omega : t ≤ q.tree.T) mass
    (fun v => (n/o.data.C)*a v+(1/o.gap.constants.gap)*w.pay v+o.data.ξ) ?_).trans ?_
  · intro v hv
    apply point hn y o.gap.transfer.2.2.1 o.gap.args.1.le
    · unfold Flow.pay
      split
      · exact le_max_right _ _
      exact le_rfl
    intro d m
    obtain ⟨i,hv',hi⟩ := winner cols laws f algebra hv ht _ u d m
    unfold Flow.pay w
    rw [hv']
    exact hi.trans (le_max_left _ _)
  rw [Flow.affine]
  have k := mul_le_mul_of_nonneg_left limit (by positivity : 0 ≤ (n:ℝ)/o.data.C)
  change (n/o.data.C)*w.mean t a ≤ (n/o.data.C)*(o.data.cap/n) at k
  rw [show (n/o.data.C)*(o.data.cap/n)=o.data.cap/o.data.C by field_simp] at k
  rw [one_div,inv_mul_eq_div]
  change (n/o.data.C)*w.mean t a + w.mean t w.pay/o.gap.constants.gap+o.data.ξ ≤ _
  linarith only [k]

theorem massDecreases (tree : ReadTree A B q.tree.config) (cols : ColumnLaws I L)
    (laws : P2SliceInterface A) (η : Flags n) (t : ℕ) (ht : t < q.tree.opening.data.T) :
    (tree.flow η).mean q.tree.opening.data.T mass ≤ (tree.flow η).mean t mass := by
  have h := tree.validFlow laws η (b:=3) (by omega) (by omega)
  have dec : ∀ j < q.tree.opening.data.T, (tree.flow η).mean (j+1) mass ≤
      (tree.flow η).mean j mass := by
    intro j hj
    apply carry h (by unfold TreeScale.T;omega)
    intro v hv
    obtain ⟨_,g⟩ := openingRead cols hv hj
    exact ⟨_,g⟩
  suffices ∀ i, t ≤ i → i ≤ q.tree.opening.data.T →
    (tree.flow η).mean i mass ≤ (tree.flow η).mean t mass from this _ ht.le le_rfl
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ i hi ih => exact fun k => (dec _ k).trans (ih (by omega))
