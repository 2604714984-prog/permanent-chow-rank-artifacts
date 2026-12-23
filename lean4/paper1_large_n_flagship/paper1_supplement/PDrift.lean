import PermExit1P2.DOutStake

/-! Keep the actual cutoff t until the end of the skipped-site drift estimate. -/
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

theorem avgMix_at_cutoff (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    (three : TableLaw tree r.quad.sel.tree.threeFine)
    (good : Good r.quad.sel.tree L tree.openSites η) (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (score : tree.costAt t η ≤ z.base.caps.read*z.span.excess+r.quad.sel.tree.selectionError)
    (meshBound : mesh n ≤ 1) :
    (tree.flow η).mean (atTime r.quad t) (DMix.localMix 0) ≤ tauBudget z / t := by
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
  have ht' : 0 < (t:ℝ) := by exact_mod_cast r.quad.sel.interval.1.trans (mem_Ico.mp ht).1
  have htn : (t:ℝ) ≤ n := by exact_mod_cast (show t ≤ n by have := (mem_Ico.mp ht).2;omega)
  have a := z.base.read.2
  have b : 0 < z.base.caps.K := by linarith [z.base.read.1]
  have i := sitePositive z
  have j := r.quad.sel.score
  have q : 0 ≤ stakeBudget z := by unfold stakeBudget siteBudget;positivity
  rw [show 160/(n:ℝ)*((n:ℝ)/t*stakeBudget z)=160*stakeBudget z/t by
    field_simp]
  unfold gapBill tauBudget
  rw [← mul_div_assoc (80:ℝ), add_div (160*stakeBudget z)]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) ht' htn)

end Perm86.P2.Ending
