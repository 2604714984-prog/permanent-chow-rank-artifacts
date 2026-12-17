module

public import PermExit1P2.FixedPlan

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}
open Filter
open scoped Topology

theorem scalesUniform (hj : JohnsonNumbers src) (C a : ℝ)
    (hC : 0 < C) (ha : 0 < a) (hu : a ≤ 1) (x y E : ℕ → ℝ)
    (K₀ M₀ : ℝ) (hk : 0 < K₀) (hm : 1 ≤ M₀)
    (K M R : EndPlan src → ℝ) (pos : ∀ e, 0 < K e ∧ 1 ≤ M e ∧ 1 ≤ R e ∧ quadPrice e ≤ R e) :
    ∃ f : ∀ b, ∀ hb : 3 ≤ b, FixedDegreePlan src b hb,
      (∀ b hb n hn, E b ≤ ((f b hb).fine n hn).caps.err ∧
       ((f b hb).fine n hn).tiny.constants.lex = a ∧
       ((f b hb).fine n hn).drift = driftStar b (x b) (y b)) ∧
      ∃ p : NumericPlan src, p.end.base.three = f 3 le_rfl ∧
        (∀ n h, (p.at n h).C_ret = R p.end ∧ (p.at n h).quad.sel.tree.opening.gap.constants.K = K p.end ∧
          (p.at n h).quad.sel.tree.opening.gap.constants.mix = M p.end) ∧
        ∃ N ≥ p.N, ∀ n ≥ N, Nonempty (LocalNumeric p n) := by
  choose f hf using fun b (hb : 3 ≤ b) => fixedUniform src hb hC ha hu (x b) (y b) (E b)
  exact ⟨f,fun b hb => (hf b hb).1,numericUniform f hj K₀ M₀ hk hm K M R pos⟩

/-- 仅证明全套数值条件相容。不据此对实际切片调用迹估计或影响量估计。 -/
theorem scalesExist (hj : JohnsonNumbers src) :
    ∃ p : NumericPlan src, ∃ N ≥ p.N, ∀ n ≥ N, Nonempty (LocalNumeric p n) := by
  obtain ⟨_,_,p,_,_,h⟩ := scalesUniform hj 1 1 zero_lt_one zero_lt_one le_rfl
    (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 1 zero_lt_one le_rfl
    (fun _ => 1) (fun _ => 1) (fun e => max 1 (quadPrice e))
    (fun _ => ⟨zero_lt_one,le_rfl,le_max_left _ _,le_max_right _ _⟩)
  exact ⟨p,h⟩

universe u

theorem scalesApply (hj : JohnsonNumbers src) (C a : ℝ)
    (hC : 0 < C) (ha : 0 < a) (hu : a ≤ 1) (x y E : ℕ → ℝ)
    (K₀ M₀ : ℝ) (hk : 0 < K₀) (hm : 1 ≤ M₀)
    (K M R : EndPlan src → ℝ) (pos : ∀ e, 0 < K e ∧ 1 ≤ M e ∧ 1 ≤ R e ∧ quadPrice e ≤ R e) :
    ∃ p : NumericPlan src, (∀ n h, (p.at n h).C_ret = R p.end ∧
      (p.at n h).quad.sel.tree.opening.gap.constants.K = K p.end ∧
      (p.at n h).quad.sel.tree.opening.gap.constants.mix = M p.end) ∧
      ∃ N ≥ p.N, ∀ n ≥ N, ∃ v : LocalNumeric p n,
        appliesToTrees.{u} v.all.quad.sel ∧ appliesToLeaves.{u} v.all.quad := by
  obtain ⟨_,_,p,_,z,_⟩ := scalesUniform hj C a hC ha hu x y E K₀ M₀ hk hm K M R pos
  obtain ⟨N,h,d⟩ := planApplication.{u} p
  refine ⟨p,z,N,h,fun n hn => ?_⟩
  obtain ⟨v,t,l,_⟩ := d n hn
  exact ⟨v,t,l⟩

