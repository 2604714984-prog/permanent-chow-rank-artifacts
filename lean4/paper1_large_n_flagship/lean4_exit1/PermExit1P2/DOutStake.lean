module

public import PermExit1P2.DOutLocal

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

open Starting

def stakeBudget (z : EndPlan src) := 2*(siteBudget z+siteFactor z)+siteBudget z

theorem stakeBound (laws : P2SliceInterface A) (three : TableLaw tree r.quad.sel.tree.threeFine)
    (good : Good r.quad.sel.tree L tree.openSites η) (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (score : tree.costAt t η ≤ z.base.caps.read*z.span.excess+r.quad.sel.tree.selectionError)
    (meshBound : mesh n ≤ 1) :
    (tree.flow η).mean (atTime r.quad t) stakes ≤ (n:ℝ)/t*stakeBudget z := by
  let a := r.quad.sel
  let w := tree.flow η
  let k := atTime r.quad t
  have time := a.tree.time.1
  have ut : t < trialLimit n := (mem_Ico.mp ht).2
  have cap : k ≤ a.tree.T := Nat.add_le_add_left ut.le _
  have hn : (k:ℝ) ≤ n := by
    exact_mod_cast (show k ≤ n by unfold TreeScale.T at cap;omega)
  have tl : t ≤ k := Nat.le_add_left _ _
  have tp := a.interval.1.trans (mem_Ico.mp ht).1
  have pt : (0:ℝ) < t := by exact_mod_cast tp
  have pk : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have pn := pk.trans_le hn
  have h : 1 ≤ (n:ℝ)/t :=
    (one_le_div pt).mpr ((show (t:ℝ) ≤ k by exact_mod_cast tl).trans hn)
  let g := fun W => (w.follow W k).Rᶜ
  have size : LeafSets w k (n/(k:ℝ)) g := by
    intro W _
    refine ⟨Subset.refl _,?_⟩
    rw [div_mul_cancel₀ _ pk.ne']
    exact_mod_cast (show (g W).card ≤ n by simpa using card_le_univ (g W))
  have v := ReadTree.leafMeanBound a tree laws three good ht _ _ size
  have live := tree.validFlow laws η (b:=3) (by omega) (by omega)
  rw [← tree.answerLaw η live _ cap]
  refine v.trans ?_
  change (1+mesh n)*(tree.skipTotal t η+k/(n:ℝ)*siteFactor z)+((n:ℝ)/k)*k*tree.nextFee t η ≤ _
  rw [div_mul_cancel₀ _ pk.ne']
  obtain ⟨h₁,h₂⟩ := scoreBudget a tree three ht score
  have j := tree.chargesNonneg η t
  have y := sitePositive z
  have q : 0 ≤ siteBudget z := j.1.trans h₁
  have u : 1 ≤ √(log n) := Real.one_le_sqrt.mpr (by linarith [a.tree.raised.logHuge])
  have p : t*tree.nextFee t η ≤ siteBudget z :=
    h₂.trans (div_le_self q u)
  rw [stakeBudget,mul_add ((n:ℝ)/t)]
  refine add_le_add (le_trans ?_ (le_mul_of_one_le_left (by positivity) h)) ?_
  · exact mul_le_mul (by linarith) (add_le_add h₁
      (mul_le_of_le_one_left y ((div_le_one pn).mpr hn))) (by have := j.1;positivity)
      (by norm_num)
  rw [div_mul_eq_mul_div,le_div_iff₀ pt]
  linarith only [mul_le_mul_of_nonneg_left p pn.le]

def tauBudget (z : EndPlan src) := 160*stakeBudget z+80*(2*z.base.caps.K+20)

theorem avgMix (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    (three : TableLaw tree r.quad.sel.tree.threeFine)
    (good : Good r.quad.sel.tree L tree.openSites η) (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (score : tree.costAt t η ≤ z.base.caps.read*z.span.excess+r.quad.sel.tree.selectionError)
    (meshBound : mesh n ≤ 1) :
    (tree.flow η).mean (atTime r.quad t) (DMix.localMix 0) ≤ tauBudget z * power n (-4) 5 := by
  let w := tree.flow η
  let k := atTime r.quad t
  have cap : k ≤ r.quad.T := Nat.add_le_add_left (mem_Ico.mp ht).2.le _
  have live := tree.validFlow laws η (b:=3) (by omega) (by omega)
  have c := live.mono cap (DMix.localMix 0) (fun v => 160/(n:ℝ)*stakes v+80*readLoss v)
    (fun v hv => mixByStake cols laws alg f hv cap good)
  rw [Flow.linear] at c
  apply c.trans
  have g := stakeBound laws three good ht score meshBound
  have x := meanLoss live cap three
  refine (add_le_add (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 160/(n:ℝ)))
    (mul_le_mul_of_nonneg_left x (by norm_num : (0:ℝ) ≤ 80))).trans ?_
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have time := r.quad.sel.tree.time.1
  have y : power n 4 5 ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast (mem_Ico.mp ht).1)
  have e : power n 4 5 ≤ n := y.trans (by
    exact_mod_cast (show t ≤ n by have := (mem_Ico.mp ht).2;omega))
  have d : 0 < power n 4 5 := by unfold power;positivity
  have a := z.base.read.2
  have b : 0 < z.base.caps.K := by linarith [z.base.read.1]
  have i := sitePositive z
  have j := r.quad.sel.score
  have q : 0 ≤ stakeBudget z := by unfold stakeBudget siteBudget;positivity
  rw [show 160/(n:ℝ)*((n:ℝ)/t*stakeBudget z)=160*stakeBudget z/t by
    have := d.trans_le y
    field_simp]
  unfold gapBill tauBudget
  rw [power,neg_div,Real.rpow_neg pn.le,← div_eq_mul_inv,← mul_div_assoc (80:ℝ),add_div (160*stakeBudget z)]
  exact add_le_add (div_le_div_of_nonneg_left (by positivity) d y)
    (div_le_div_of_nonneg_left (by positivity) d e)
