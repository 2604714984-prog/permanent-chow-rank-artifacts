module

public import PermExit1P2.SkipPotential

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable {s : ℕ}

theorem Flow.linear (w : Flow K n s) (t : ℕ) (f g : Cursor K n s → ℝ) (a b : ℝ) :
    w.mean t (fun v => a*f v+b*g v) = a*w.mean t f+b*w.mean t g := by
  simpa only [add_zero] using w.affine t f g a b 0

theorem Flow.plus (w : Flow K n s) (t : ℕ) (f g : Cursor K n s → ℝ) :
    w.mean t (fun v => f v+g v) = w.mean t f+w.mean t g := by
  simpa only [one_mul] using w.linear t f g 1 1

theorem noOpeningSkip (w : Flow K n s) (v : Cursor K n s) (h : v.clock < w.cfg.opening) :
    skipFee w v = 0 := by
  unfold skipFee Flow.act Cursor.decideAction
  simp only [h,true_or,ite_true]
  split <;> grind

theorem Flow.bagStep (w : Flow K n s) (v : Cursor K n s)
    (lo : 0 < v.occupation) (hi : v.occupation < v.m)
    (live : ∀ i, w.act v = .read i → v.LiveBand i 3)
    {T : ℕ} (ht : v.skips.card ≤ T) :
    w.transition Cursor.bag v ≤ v.bag + (1*skipFee w v+(4*T/n:ℝ)*w.pay v) := by
  unfold transition θ skipFee pay child
  cases ha : w.act v with
  | stop =>
    have eq : ∀ b, v.next w.L w.cfg w.table (fun _ => b) = v.frozen := by
      intro b
      unfold act at ha
      unfold Cursor.next
      split <;> grind
    simp [eq,Cursor.bag,Cursor.signedSlot,Cursor.frozen,Cursor.fraction,Cursor.level,
      Cursor.occupation,Cursor.m,mixMean]
  | read i =>
    have hf := v.fresh w.L w.cfg w.table (Or.inl ha)
    rw [nextRead v _ _ _ _ hf ha,nextRead v _ _ _ _ hf ha, mul_zero,zero_add]
    exact v.bagDrift i hf (live i ha) w.cfg w.L ht
  | skip i =>
    have hf := v.fresh w.L w.cfg w.table (Or.inr ha)
    have hn : i ∉ v.skips := fun h => mem_compl.mp hf (mem_union_right _ h)
    rw [nextSkip v _ _ _ _ hf ha,nextSkip v _ _ _ _ hf ha]
    simp only [mixMean,zero_mul,one_mul,sub_zero,zero_add,mul_zero,add_zero]
    change 4*(∑ j ∈ insert i v.skips, v.signedSlot j) ≤ 4*(∑ j ∈ v.skips,v.signedSlot j)+_
    rw [sum_insert hn]
    linarith only [v.signCap lo hi i]

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {src : P2NumericInterface}
    {e : EndPlan src} {r : TreeScale n e} {q : SelectScale n e}

namespace ReadTree
variable (tree : ReadTree A B r.config) (laws : P2SliceInterface A)

theorem bagAt (tree : ReadTree A B r.config) (laws : P2SliceInterface A)
    (ξ : Flags n) (T t : ℕ) (ht : t ≤ T) (ht' : T ≤ r.T) :
    (tree.flow ξ).mean t Cursor.bag ≤
      ∑ i ∈ range t, (tree.fee i ξ skipFee+(4*T/n:ℝ)*tree.fee i ξ Flow.pay) := by
  let w := tree.flow ξ
  have h : w.valid 3 r.T := tree.validFlow laws ξ (by decide) (by omega)
  induction t with
  | zero => simp [Flow.mean,flow,root,Cursor.bag]
  | succ t ih =>
    have hs : t < r.T := ht.trans ht'
    have a : w.mean t (w.transition Cursor.bag) ≤
        w.mean t (fun v => v.bag+(1*skipFee w v+(4*T/n:ℝ)*w.pay v)) := by
      apply h.mono hs.le
      intro v hv
      have d := (tree.timeInfo hv hs).2.1
      have g := r.stepRoom (b:=3) A.valid.2 (show v.R.card ≤ r.T by omega)
        (card_le_card v.subset) (by omega)
      exact w.bagStep v g.1 (lt_of_le_of_lt (Nat.le_add_right _ _) g.2.1)
        (h t hs v hv) (by omega)
    rw [Flow.plus,Flow.linear,one_mul] at a
    rw [Flow.mean,sum_range_succ]
    have er : tree.fee t ξ Flow.pay = w.mean t w.pay := tree.answerLaw ξ h t hs.le w.pay
    have es : tree.fee t ξ skipFee = w.mean t (skipFee w) := tree.answerLaw ξ h t hs.le (skipFee w)
    rw [er,es]
    exact a.trans (add_le_add (ih (by omega)) le_rfl)

theorem bagBound (tree : ReadTree A B r.config) (laws : P2SliceInterface A)
    (caps : TableLaw tree r.threeFine) (ξ : Flags n) (t : ℕ) (ht : t < trialLimit n) :
    let T := r.opening.data.T+t
    (tree.flow ξ).mean T Cursor.bag ≤ tree.skipTotal t ξ+(4*T/n:ℝ)*e.base.caps.read := by
  let T := r.opening.data.T+t
  have ht' : T ≤ r.T := Nat.add_le_add_left ht.le _
  have h := tree.bagAt laws ξ T T le_rfl ht'
  have z : ∑ i ∈ range r.opening.data.T, tree.fee i ξ skipFee = 0 := by
    apply sum_eq_zero
    intro i hi
    unfold fee fixedMean
    rw [div_eq_zero_iff]
    left
    apply sum_eq_zero
    intro W _
    apply noOpeningSkip
    rw [Flow.clockFollow]
    change 0+i < r.opening.data.T
    simpa using mem_range.mp hi
  have d : ∑ i ∈ range T, tree.fee i ξ skipFee = tree.skipTotal t ξ := by
    unfold T
    rw [sum_range_add,z,zero_add]
    rfl
  rw [sum_add_distrib,← mul_sum,d] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (caps ξ T ht').2.2 (by positivity)))
end ReadTree
