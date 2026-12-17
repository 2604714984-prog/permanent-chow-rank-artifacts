module

public import PermExit1P2.DOutDebit
public import PermExit1P2.DOutJoint

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical

universe u
variable {K : Type u} [Field K] {n s : ℕ} {L : Parent K n} {src : P2NumericInterface}

open Starting Quad

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {z : EndPlan src} {r : ReturnScale n z}
    {η : Flags n} {t : ℕ} {tree : ReadTree A B r.quad.sel.tree.config}
    {v : Cursor K n A.s}

theorem carryMass (live : (tree.flow η).valid 3 r.quad.T)
    (ht : t < r.quad.T) :
    let w := tree.flow η
    w.mean (t+1) Starting.mass ≤ w.mean t Starting.mass := by
  intro w
  rw [Flow.mean]
  apply live.mono ht.le
  intro v hv
  cases h : w.act v with
  | read i =>
    have e := readNormal live ht hv h
    obtain ⟨p,q⟩ := live.probability ht hv
    rw [← sub_nonneg] at q
    unfold Flow.transition mixMean at e ⊢
    apply le_min
    · exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) p)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) q)) e.le
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) p)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) q)) ?_
    change _ = _ at e
    unfold w at *
    linarith
  | skip i =>
    have hi := v.fresh w.L w.cfg w.table (Or.inr h)
    have hu : w.child v false = v.skip i hi := nextSkip v _ _ false i hi h
    change w.transition Starting.mass v ≤ _
    simp only [Flow.transition,Flow.θ,h,mixMean,zero_mul,sub_zero,one_mul,zero_add,hu]
    exact le_rfl
  | stop =>
    have hu : w.child v false = v.frozen := by
      unfold Flow.child Cursor.next
      unfold Flow.act at h
      split <;> grind
    change w.transition Starting.mass v ≤ _
    simp only [Flow.transition,Flow.θ,h,mixMean,zero_mul,sub_zero,one_mul,zero_add,hu]
    exact le_rfl

theorem lastMass (live : (tree.flow η).valid 3 r.quad.T)
    (ht : t ≤ trialLimit n)
    (early : (tree.flow η).mean r.quad.sel.tree.opening.data.T Starting.mass ≤ z.span.ζ) :
    (tree.flow η).mean (atTime r.quad t) Starting.mass ≤ z.span.ζ := by
  induction t with
  | zero => exact early
  | succ t ih => exact (carryMass live (show atTime r.quad t < r.quad.T from
      Nat.add_lt_add_left ht _)).trans (ih (by omega))

def tailDebit (v : Cursor K n s) (H : Flags n) := stopped v + extra v H

omit [CharZero K] in
theorem tailPos (v : Cursor K n s) (H : Flags n) : 0 ≤ tailDebit v H := by
  apply add_nonneg
  · unfold stopped bad
    split <;> norm_num
  apply urnPositive
  intro j
  split <;> norm_num

theorem jointReached {Z : Space K n (A.s+2)} (h : joint tree η t v Z) :
    (tree.flow η).reached t v := by
  induction h with
  | root => rfl
  | @step j v' _ _ b hu => exact ⟨v',b,hu,rfl⟩

def leafTrace (r : ReturnScale n z) (tree : ReadTree A B r.quad.sel.tree.config)
    (η : Flags n) (k : ℕ) (C : ℝ) :=
  let w := tree.flow η
  ∀ F : Cursor K n A.s → Flags n, (∀ v, w.reached k v → Leaf (a:=r.quad) tree η k v (F v)) →
    ∃ E : Cursor K n A.s → ℝ, (∀ v, w.reached k v → 0 ≤ E v) ∧
    (∀ v Z, joint tree η k v Z →
      adjusted v (F v)-E v-2*tailDebit v (F v) ≤ outLevel v Z) ∧
    n*w.mean k E ≤ 4*z.quadratic.trace*w.mean k Starting.mass+C*logProducts n

theorem charged (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    (p : paid r)
    (three : TableLaw tree r.quad.sel.tree.threeFine) (long : TableLaw tree r.quad.sel.tree.longFine)
    (good : Good r.quad.sel.tree L tree.openSites η) (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (score : tree.costAt t η ≤ z.base.caps.read*z.span.excess+r.quad.sel.tree.selectionError) :
    let k := atTime r.quad t
    let w := tree.flow η
    ∀ F : Cursor K n A.s → Flags n, (∀ v, w.reached k v → Leaf (a:=r.quad) tree η k v (F v)) →
      w.mean k (fun v => debit v (F v)) ≤ (2/n:ℝ)*unitCost z*tree.skipTotal t η+r.residual/n ∧
      w.mean k (fun v => tailDebit v (F v)) ≤ r.exception := by
  intro k w
  have h := (scoreBudget r.quad.sel tree three ht score).1
  intro F y
  have c := byCursor r.quad tree cols laws alg f three long good ht score F y
  have hu : k ≤ r.quad.T := Nat.add_le_add_left (mem_Ico.mp ht).2.le _
  have live := tree.validFlow laws η (b:=3) (by omega) (by omega)
  refine ⟨?_,?_⟩
  · rw [← tree.answerLaw η live k hu]
    exact c.trans (p _ h)
  unfold tailDebit
  rw [Flow.plus,← tree.answerLaw η live k hu,← tree.answerLaw η live k hu]
  exact unionCost tree laws η hu (fun W => F (w.follow W k))
    (fun W => (y _ (w.followReached W k)).2.2.1)
