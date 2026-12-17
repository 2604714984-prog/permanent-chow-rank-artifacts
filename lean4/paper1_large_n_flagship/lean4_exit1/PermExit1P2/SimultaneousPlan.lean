module

public import PermExit1P2.PaidPlan

@[expose] public section
noncomputable section
namespace Perm86.P2.Link
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Tall Initial Filter
open scoped Topology

theorem simultaneous (hj : JohnsonNumbers src) (j : Four.Johnson src)
    (x y E : ℕ → ℝ) (R : EndPlan src → ℝ) (hR : ∀ e, 1 ≤ R e ∧ quadPrice e ≤ R e) :
    ∃ p : NumericPlan src, (∀ n h, (p.at n h).C_ret = R p.end) ∧
      (∀ n h, Four.applied.{u} (p.end.base.four n h)) ∧
      ∃ N ≥ p.N, ∀ n ≥ N, ∃ a : LocalNumeric p n,
        readyCoarse a.coarse ∧ E 3 ≤ a.coarse.caps.big ∧
        let r := a.all.quad.sel.tree
        (∀ d hd, usable (r.threeFine.high d hd)) ∧ (∀ d hd, usable (r.longFine.high d hd)) ∧
        Tiny.used.{u} r.threeFine.tiny ∧ Four.applied.{u} r.opening.gap ∧
        appliesToTrees.{u} a.all.quad.sel ∧ appliesToLeaves.{u} a.all.quad := by
  obtain ⟨three,ht,hc⟩ := blend src (x 3) (y 3) (E 3)
  choose f hf using fun b (hb : 3 ≤ b) =>
    fixedUniform src hb (by norm_num : (0:ℝ)<215040)
      Tiny.entropyPositive.1 Tiny.entropyPositive.2 (x b) (y b) (E b)
  let F : ∀ b, ∀ hb : 3 ≤ b, FixedDegreePlan src b hb := fun b hb => by
    by_cases h : b=3
    · subst b;exact three
    exact f b hb
  obtain ⟨p,k,e,d⟩ := Four.alignedPlan F hj R hR
  have eq : p.end.base.three = three := e.trans (by simp [F])
  obtain ⟨b,c⟩ := Four.bothApplications.{u} j k
  obtain ⟨N,h,z⟩ := planApplication.{u} p
  obtain ⟨M,q⟩ := eventually_atTop.mp (prefixEventually 3 Tiny.rate.1)
  obtain ⟨D,v⟩ := eventually_atTop.mp (prefixEventually (p.end.span.L+3) Tiny.rate.1)
  have co : ∀ n h, readyCoarse (p.end.base.three.coarse rfl n h) ∧
      E 3 ≤ (p.end.base.three.coarse rfl n h).caps.big := by rw [eq];exact hc
  have pr : ∀ n h, (p.end.base.three.fine n h).tiny.constants.lex = Tiny.entropyRate := by
    rw [eq];exact fun n h => (ht n h).1
  refine ⟨p,d,b,max D (max N M),by omega,fun n hn => ?_⟩
  obtain ⟨a,u,w,_⟩ := z n (by omega)
  have price : a.all.quad.sel.tree.threeFine.tiny.constants.lex=Tiny.entropyRate :=
    pr n (p.end.base.large.trans (le_max_left _ _ |>.trans a.all.quad.sel.tree.time.2))
  obtain ⟨y₀,y₁⟩ := co n (p.end.base.large.trans (le_max_left _ _ |>.trans a.all.quad.sel.tree.time.2))
  refine ⟨a,y₀,y₁,fineUsable _ (q n (by omega)),fineUsable _ (v n (by omega)),
    ⟨price,?_⟩,c n a.large,u,w⟩
  intro K _ _ L I n2 A B bd alg law sl g
  exact tiny16 B _ bd alg law sl g a.all.quad.sel.tree.raised (q n (by omega)) price
