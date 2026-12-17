module

public import PermExit1P2.DOutCompare

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical

universe u
variable {K : Type u} [Field K] {n s : ℕ} {L : Parent K n} {src : P2NumericInterface}

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {z : EndPlan src} {r : ReturnScale n z}
    {η : Flags n} {t : ℕ} {tree : ReadTree A B r.quad.sel.tree.config}
    {v : Cursor K n A.s}

open Starting Quad
variable {D : ℝ}

def fineCost (z : EndPlan src) (D : ℝ) := 2*D+4*D*tauBudget z

theorem alphaEstimate (hn : 0 < n)  :
    n*alphaMix n*power n (-4) 5 ≤ logProducts n := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have s : (n:ℝ)*power n (-1) 4 = power n 3 4 := by
    unfold power
    rw [mul_comm,← Real.rpow_add_one h.ne']
    norm_num
  unfold logProducts alphaMix
  rw [← mul_assoc,s]
  apply le_trans _ (le_add_of_nonneg_left (by unfold power;positivity))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by unfold power;positivity)

theorem tauPos (r : ReturnScale n z) : 0 ≤ tauBudget z := by
  have a := z.base.read.2
  have b : 0 < z.base.caps.K := by linarith [z.base.read.1]
  have i := sitePositive z
  have j := r.quad.sel.score
  unfold tauBudget stakeBudget siteBudget
  positivity

theorem exactTrace (price : src.tracePair = Physical.price)
    (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j) (sq : SquareProduct I)
    (three : TableLaw tree r.quad.sel.tree.threeFine)
    (good : Good r.quad.sel.tree L tree.openSites η) (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (score : tree.costAt t η ≤ z.base.caps.read*z.span.excess+r.quad.sel.tree.selectionError)
    (meshBound : mesh n ≤ 1) (hd : 0 < D) (cp : windowPrice n z.quadratic.trace D) :
    leafTrace r tree η (atTime r.quad t) (fineCost z D) := by
  intro F hF
  let w := tree.flow η
  let k := atTime r.quad t
  have cap : k ≤ r.quad.T := Nat.add_le_add_left (mem_Ico.mp ht).2.le _
  let C := z.quadratic.trace
  refine ⟨traceDebit C D,fun _ hv => tracePos laws hd hv cap,
    fun v Z h => compareLeaf price laws sq h cap (hF v (jointReached h)) hd cp,?_⟩
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have g := avgMix cols laws alg f three good ht score meshBound
  have h : (n:ℝ)*alphaMix n*w.mean k (DMix.localMix 0) ≤ logProducts n*tauBudget z := by
    have q := tauPos r
    refine le_trans (mul_le_mul_of_nonneg_left g (by unfold alphaMix power;positivity)) ?_
    rw [mul_comm (tauBudget z),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (alphaEstimate (by omega)) q
  have step := w.affine k Starting.mass (DMix.localMix 0) (4*C/n) (4*D*alphaMix n) (2*D*(logProducts n/n))
  have eq : w.mean k (traceDebit C D) =
      4*C/n*w.mean k Starting.mass+4*D*alphaMix n*w.mean k (DMix.localMix 0)+
      2*D*(logProducts n/n) := by
    convert step using 2
    funext v
    unfold traceDebit
    ring
  rw [eq]
  change (n:ℝ)*(4*C/n*w.mean k Starting.mass+4*D*alphaMix n*w.mean k (DMix.localMix 0)+
    2*D*(logProducts n/n)) ≤ 4*C*w.mean k Starting.mass+fineCost z D*logProducts n
  unfold fineCost
  rw [mul_add,mul_add,← mul_assoc, mul_div_cancel₀ _ pn.ne',mul_left_comm (n:ℝ) (2*D),
    mul_div_cancel₀ _ pn.ne']
  linarith only [mul_le_mul_of_nonneg_left h hd.le]
