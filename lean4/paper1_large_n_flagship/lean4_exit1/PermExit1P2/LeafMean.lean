module

public import PermExit1P2.LeafCost

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {src : P2NumericInterface}
    {e : EndPlan src} {r : TreeScale n e} {q : SelectScale n e}

variable {s : ℕ}
omit [CharZero K] in
theorem Flow.leafMean (w : Flow K n s) (C : ℝ) (T : ℕ) :
    w.mean T (leafCap w C T) =
    (1+mesh n)*(w.mean T Cursor.bag+3*T*(w.mean T (fun v => |v.gap 3|)+10/n))+
    C*T*(w.mean T w.pay+w.mean T (skipFee w)) := by
  have a := w.affine T (fun v => |v.gap 3|) Cursor.bag 1 0 (10/n)
  simp only [one_mul,zero_mul,add_zero] at a
  have b := w.linear T Cursor.bag (fun v => |v.gap 3|+10/n) 1 (3*T)
  simp only [one_mul,a] at b
  unfold leafCap
  rw [Flow.linear,b,Flow.plus]

def siteFactor (e : EndPlan src) := 4*e.base.caps.read+3*(2*e.base.caps.K+20)

def LeafSets (w : Flow K n s) (T : ℕ) (C : ℝ) (H : Flags n → Flags n) :=
  ∀ W ∈ (univ : Flags n).powersetCard s,
    H W ⊆ (w.follow W T).Rᶜ ∧ ((H W).card:ℝ) ≤ C*T

def subsetMean (w : Flow K n s) (T : ℕ) (H : Flags n → Flags n) :=
  fixedMean univ (fun W => ∑ j ∈ H W, stake (w.follow W T) j) s

theorem ReadTree.leafMeanBound (q : SelectScale n e) (tree : ReadTree A B q.tree.config)
    (laws : P2SliceInterface A) (caps : TableLaw tree q.tree.threeFine)
    {ξ : Flags n} (good : Good q.tree L tree.openSites ξ)
    {t : ℕ} (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (C : ℝ) (H : Flags n → Flags n)
    (size : LeafSets (tree.flow ξ) (q.tree.opening.data.T+t) C H) :
    let T := q.tree.opening.data.T+t
    subsetMean (tree.flow ξ) T H ≤
      (1+mesh n)*(tree.skipTotal t ξ+T/(n:ℝ)*siteFactor e)+C*T*tree.nextFee t ξ := by
  let T := q.tree.opening.data.T+t
  let w := tree.flow ξ
  have h : T ≤ q.tree.T := Nat.add_le_add_left (mem_Ico.mp ht).2.le _
  have valid := tree.validFlow laws ξ (show 1 ≤ 3 by decide) (by omega)
  have a : subsetMean w T H ≤ w.mean T (leafCap w C T) := by
    rw [← tree.answerLaw ξ valid T h]
    refine fixedOrder _ _ fun W hW => ?_
    exact leafCost q tree laws good ht (w.followReached W T) C _ (size W hW).1 (size W hW).2
  have b := tree.bagBound laws caps ξ t (mem_Ico.mp ht).2
  have d : w.mean T (fun v => |v.gap 3|) ≤ (2*e.base.caps.K+10)/n := by
    rw [← tree.answerLaw ξ valid T h]
    have g : q.tree.threeFine.caps.K = e.base.caps.K := by
      linarith only [q.tree.readCost,e.base.read.1]
    have u := (caps ξ T h).2.1
    rw [g] at u
    norm_num at u
    exact u.trans_eq (by ring)
  have u : w.mean T w.pay + w.mean T (skipFee w) = tree.nextFee t ξ := by
    rw [← tree.answerLaw ξ valid T h,← tree.answerLaw ξ valid T h]
    rfl
  rw [Flow.leafMean,u] at a
  apply a.trans
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith [meshPositive n])) le_rfl
  apply (add_le_add b (mul_le_mul_of_nonneg_left (add_le_add d (le_refl (10/(n:ℝ))))
    (by positivity : 0 ≤ 3*(T:ℝ)))).trans_eq
  unfold T siteFactor
  ring

def siteBudget (e : EndPlan src) := e.base.caps.read*(250+4*e.span.excess)

theorem scoreBudget (q : SelectScale n e) (tree : ReadTree A B q.tree.config)
    (caps : TableLaw tree q.tree.threeFine)
    {t : ℕ} (ht : t ∈ Ico (firstTrial n) (trialLimit n)) {ξ : Flags n}
    (score : tree.costAt t ξ ≤ e.base.caps.read*e.span.excess+q.tree.selectionError) :
    tree.skipTotal t ξ ≤ siteBudget e ∧
    t*tree.nextFee t ξ ≤ siteBudget e / √(log n) := by
  have hu := (mem_Ico.mp ht).2
  have hp := e.base.read.2
  have hq := q.score
  have h₁ := q.mass.2
  have h₂ := q.mass.1
  have a : 1 ≤ √(log n) := Real.one_le_sqrt.mpr (by linarith [q.tree.raised.logHuge])
  have b : 1/3 ≤ e.span.rate*√(log n) := e.order.2.1.le.trans
    (le_mul_of_one_le_right (by linarith [e.order.2.1]) a)
  have up : 40*e.base.caps.read/(e.span.rate*√(log n)) ≤ 120*e.base.caps.read := by
    rw [div_le_iff₀ (by linarith : 0 < e.span.rate*√(log n))]
    linarith [mul_le_mul_of_nonneg_left b hp.le]
  have c : q.tree.selectionError ≤ e.base.caps.read*(242+e.span.excess) := by
    unfold TreeScale.selectionError
    dsimp only
    rw [div_le_iff₀ (by linarith : 0 < 1-q.tree.bad)]
    linarith only [up,hp,mul_le_mul_of_nonneg_left h₁.le
      (by positivity : 0 ≤ e.base.caps.read*(243+2*e.span.excess))]
  obtain ⟨d,f⟩ := tree.chargesNonneg ξ t
  have m : 0 ≤ √(log n)*(t*tree.nextFee t ξ) := by positivity
  have j : 0 ≤ 3/(e.span.L:ℝ)*tree.skipTotal t ξ := by positivity
  unfold ReadTree.costAt selectionCost at score
  have g : tree.skipTotal t ξ + √(log n)*(t*tree.nextFee t ξ) ≤ siteBudget e := by
    unfold siteBudget
    linarith only [score,tree.readBudget caps ξ t hu.le,c,j,hp,mul_nonneg hp.le hq]
  refine ⟨by linarith,?_⟩
  rw [le_div_iff₀ (by linarith : 0 < √(log n))]
  linarith
