module

public import PermExit1P2.ReturnUniform

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter
open scoped Topology

theorem numericFromEnd (e : EndPlan src) (p : FixedDegreePlan src (e.span.L+3) (by omega))
    (hj : JohnsonNumbers src) (K M C : ℝ) (hk : 0 < K) (hm : 1 ≤ M) (hc : 1 ≤ C)
    (cap : quadPrice e ≤ C) :
    ∃ v : NumericPlan src, v.end = e ∧
      (∀ n h, (v.at n h).C_ret = C ∧ (v.at n h).quad.sel.tree.opening.gap.constants.K = K ∧
        (v.at n h).quad.sel.tree.opening.gap.constants.mix = M ∧
        (v.at n h).quad.sel.tree.opening.data.C = openingPrice e) := by
  obtain ⟨a,c,x,s,u,w,h,N,hl,g⟩ := returnUniform e p hj K M C hk hm hc cap
  choose f hf using g
  have lim : Tendsto (planError f) atTop (𝓝 0) := by
    have q := (pickErrorLimit e h).add (endRemainderLimit e a.T C)
    rw [add_zero] at q
    apply q.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [planError,dite_eq_left hn]
    exact (hf n hn).price.symm
  have large : ∀ ε : ℝ, 0 < ε → ∃ B ≥ N, ∀ n ≥ B, 0 ≤ planError f n ∧ planError f n < ε := by
    intro ε he
    obtain ⟨B,hB⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds he))
    refine ⟨max B N,le_max_right _ _, fun n hn => ⟨?_,hB n (by omega)⟩⟩
    rw [planError,dite_eq_left (by omega : N ≤ n)]
    exact ReturnScale.nonneg _
  refine ⟨⟨e,N,hl,f,fun n hn => (hf n hn).same (hf N le_rfl),large⟩,rfl,fun n hn => ?_⟩
  have d := hf n hn
  refine ⟨d.2.2.2,?_,?_,d.1.2.2.2.2.2⟩
  · exact (congrArg FourConstants.K d.1.2.2.1).trans u
  exact (congrArg FourConstants.mix d.1.2.2.1).trans w

theorem numericUniform (fixed : ∀ b, ∀ hb : 3 ≤ b, FixedDegreePlan src b hb)
    (hj : JohnsonNumbers src) (K₀ M₀ : ℝ) (hk : 0 < K₀) (hm : 1 ≤ M₀)
    (K M C : EndPlan src → ℝ) (pos : ∀ e, 0 < K e ∧ 1 ≤ M e ∧ 1 ≤ C e ∧ quadPrice e ≤ C e) :
    ∃ p : NumericPlan src, p.end.base.three = fixed 3 le_rfl ∧
      (∀ n h, (p.at n h).C_ret = C p.end ∧ (p.at n h).quad.sel.tree.opening.gap.constants.K = K p.end ∧
        (p.at n h).quad.sel.tree.opening.gap.constants.mix = M p.end) ∧
      ∃ N ≥ p.N, ∀ n ≥ N, Nonempty (LocalNumeric p n) := by
  obtain ⟨e,h,_⟩ := extendFixedThree (fixed 3 le_rfl) hj K₀ M₀ hk hm
  obtain ⟨p,g,d⟩ := numericFromEnd e (fixed (e.span.L+3) (by omega)) hj
    (K e) (M e) (C e) (pos e).1 (pos e).2.1 (pos e).2.2.1 (pos e).2.2.2
  exact ⟨p,by rw [g,h],by subst e;exact fun n h => ⟨(d n h).1,(d n h).2.1,(d n h).2.2.1⟩,p.eventuallyLocal⟩

universe u

theorem planApplication (p : NumericPlan src) :
    ∃ N ≥ p.N, ∀ n ≥ N, ∃ a : LocalNumeric p n,
      appliesToTrees.{u} a.all.quad.sel ∧ appliesToLeaves.{u} a.all.quad ∧
      ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n) (I : P2BridgeInterface K n)
        (n2 : 2 ≤ n) (A : LocalInput I L n2) (B : StrictMax A)
        (tree : ReadTree A B a.all.quad.sel.tree.config) (ξ : Flags n)
        (b : ℕ → Bool) (k : ℕ), k ≤ a.all.quad.T →
          let w := tree.flow ξ
          let inputProb := w.likelihood b k 0
          let outputProb := w.likelihood b k 2
          0 ≤ inputProb ∧ (inputProb = 0 → outputProb = 0) ∧
            (0 < inputProb → 0 < outputProb ∧ 1-8*k/(n:ℝ) ≤ outputProb/inputProb ∧ outputProb/inputProb ≤ 1+16*k/(n:ℝ)) := by
  obtain ⟨N,h,g⟩ := p.eventuallyLocal
  refine ⟨N,h,fun n hn => ?_⟩
  obtain ⟨a⟩ := g n hn
  exact ⟨a,treeApplication _,fun _ _ _ _ _ _ _ _ tree => finalQuad40 a.all.quad tree,
    fun _ _ _ _ _ _ _ _ tree => actualRatio a.all tree⟩

