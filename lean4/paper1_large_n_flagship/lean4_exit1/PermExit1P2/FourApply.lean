module

public import PermExit1P2.FourGap
public import PermExit1P2.Numeric

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Four
open _root_.Perm86.P2.Lex
universe u
variable {K : Type u} [Field K] [CharZero K] {n m s : ℕ} {I : P2BridgeInterface K m}
    {v : CommonNode I s 3} {i : Fin m} {a ε w ξ C : ℝ} {src : P2NumericInterface}

def applied (p : FourScale src n a ξ C) : Prop :=
  priced p ∧ ∀ (K : Type u) [Field K] [CharZero K] (m s : ℕ)
    (I : P2BridgeInterface K m), P2DirectionInterface I → coefficients I s →
    ∀ v : CommonNode I s 3, Neighbor v.X s → n ≤ 2*m → m ≤ 2*n →
    Room m s a → (∀ i, activeSite v i) →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1/(n:ℝ) → (∀ i, ParentAndRepinLoss v i ε) →
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 → avgDefect v.X ⌊a*m⌋₊ ≤ w →
    density (v.Y 3)-density (v.Y 0) ≤ C/n →
    ξ ≤ density (v.Y 0) ∧ density (v.Y 0) ≤ 1-ξ →
    ∃ i, p.constants.gap ≤ difference v i ∧ 0 < p.constants.gap

theorem usePrice (j : Johnson src) {p : FourScale src n a ξ C} (k : priced p) : applied.{u} p :=
  ⟨k,fun _ _ _ _ _ _ g f v h t q b z _ l d y _ r w a c e =>
    part2_3 j g f v h t q b z l d y r w a c e p k⟩

theorem bounds (h : 0 < C) :
    0 < edgeCap (sam/2) C ∧ 1 ≤ mixCap (sam/2) C := by
  have k := edgePositive samHalfRange.1 h
  exact ⟨k,by unfold mixCap;linarith⟩

theorem rootPrice (p : FixedDegreePlan src 3 le_rfl) (hj : JohnsonNumbers src) :
    ∃ e : EndPlan src, e.base.three = p ∧ ∀ n h, priced (e.base.four n h) := by
  let v := p.fine p.N le_rfl
  have hv : 0 < v.caps.K := by linarith [v.positive.2.2.1,v.positive.2.2.2.2.2]
  obtain ⟨q,y⟩ := bounds hv
  obtain ⟨e,h,w⟩ := extendFixedThree p hj _ _ q y
  refine ⟨e,h,fun n hn => ?_⟩
  have eq : e.base.caps.K = v.caps.K := by
    rw [e.base.root.1]
    exact congrArg (fun z : FixedDegreePlan src 3 le_rfl => (z.fine z.N le_rfl).caps.K) h
  unfold priced
  rw [(w n hn).1,(w n hn).2,eq]
  exact ⟨le_rfl,le_rfl⟩

def aligned (p : NumericPlan src) := (∀ n h, priced (p.end.base.four n h)) ∧
  ∀ n h, priced (p.at n h).quad.sel.tree.opening.gap

theorem alignedPlan (fixed : ∀ b, ∀ hb : 3 ≤ b, FixedDegreePlan src b hb)
    (hj : JohnsonNumbers src) (R : EndPlan src → ℝ)
    (hR : ∀ e, 1 ≤ R e ∧ quadPrice e ≤ R e) :
    ∃ p : NumericPlan src, aligned p ∧ p.end.base.three = fixed 3 le_rfl ∧
      ∀ n h, (p.at n h).C_ret = R p.end := by
  obtain ⟨e,h,t⟩ := rootPrice (fixed 3 le_rfl) hj
  have b : 0 < max (2*e.base.caps.K+10) e.base.caps.read :=
    e.base.read.2.trans_le (le_max_right _ _)
  have q : 0 < openingPrice e := div_pos (mul_pos (by norm_num) b) e.order.2.2.2.1
  obtain ⟨x,y⟩ := bounds q
  obtain ⟨p,g,d⟩ := numericFromEnd e (fixed (e.span.L+3) (by omega)) hj
    _ _ (R e) x y (hR e).1 (hR e).2
  refine ⟨p,⟨by rw [g];exact t,fun n hn => ?_⟩,by rw [g,h],fun n hn => (d n hn).1.trans (congrArg R g.symm)⟩
  obtain ⟨_,k,l,f⟩ := d n hn
  unfold priced
  rw [k,l,f]
  exact ⟨le_rfl,le_rfl⟩

theorem bothApplications (j : Johnson src) {p : NumericPlan src} (k : aligned p) :
    (∀ n h, applied.{u} (p.end.base.four n h)) ∧
    (∀ n h, applied.{u} (p.at n h).quad.sel.tree.opening.gap) :=
  ⟨fun n h => usePrice j (k.1 n h),fun n h => usePrice j (k.2 n h)⟩

