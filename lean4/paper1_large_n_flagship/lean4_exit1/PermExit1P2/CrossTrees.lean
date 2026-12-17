module

public import PermExit1P2.SelectPlan

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter
open scoped Topology
universe u

def appliesToTrees {n : ℕ} {e : EndPlan src} (q : SelectScale n e) : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n) (I : P2BridgeInterface K n)
    (n2 : 2 ≤ n) (A : LocalInput I L n2) (B : StrictMax A) (tree : ReadTree A B q.tree.config),
    ColumnLaws I L → P2SliceInterface A →
    tree.root.shifted 3 ≤ q.tree.threeFine.caps.K/n →
    tree.root.shifted (e.span.L+3) ≤ q.tree.longFine.caps.K/n →
    CylinderLaw tree ∧ LivePinLaw q.tree L ∧
    TableLaw tree q.tree.threeFine ∧ TableLaw tree q.tree.longFine ∧
    ∃ t ∈ Ico (firstTrial n) (trialLimit n),
      t*flagAvg e.span.rate (tree.nextFee t) ≤ 40*e.base.caps.read/(e.span.rate*log n) ∧
      ∃ ξ, Good q.tree L tree.openSites ξ ∧ tree.costAt t ξ ≤ tree.price t ∧
        tree.price t ≤ e.base.caps.read*e.span.excess+q.tree.selectionError ∧
        ∀ C : ℝ, 0 < C →
          setsError tree t ξ C ∈ Set.Icc 0 (setEnvelope e C n) ∧
          Tendsto (setEnvelope e C) atTop (𝓝 0) ∧
          ∀ H, LeafSets (tree.flow ξ) (q.tree.opening.data.T+t) C H →
            subsetMean (tree.flow ξ) (q.tree.opening.data.T+t) H ≤
            tree.skipTotal t ξ+setsError tree t ξ C

theorem treeApplication {n : ℕ} {e : EndPlan src} (q : SelectScale n e) : appliesToTrees.{u} q := by
  intro K _ _ L I n2 A B tree columns laws cap₃ cap
  obtain ⟨f,g,h,_⟩ := part2_4 q.tree tree columns laws 3 (Or.inl rfl) cap₃ (fun _ => cap)
  have d := (part2_4 q.tree tree columns laws (e.span.L+3)
    (Or.inr rfl) cap₃ (fun _ => cap)).2.2.2 rfl
  exact ⟨f,g,h rfl,d,part2_5 q tree (h rfl) columns laws⟩

theorem uniformTrees (fixed : ∀ b, ∀ hb : 3 ≤ b, FixedDegreePlan src b hb)
    (hj : JohnsonNumbers src) (K₀ M₀ K₁ M₁ : ℝ) (hk₀ : 0 < K₀) (hm₀ : 1 ≤ M₀)
    (hk₁ : 0 < K₁) (hm₁ : 1 ≤ M₁) :
    ∃ e : EndPlan src, e.base.three = fixed 3 le_rfl ∧
      (∀ n h, (e.base.four n h).constants.K = K₀ ∧ (e.base.four n h).constants.mix = M₀) ∧
      ∃ a, ∃ c : FourConstants, ∃ r s, c.K = K₁ ∧ c.mix = M₁ ∧
      Tendsto (massFunction a r s) atTop (𝓝 0) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ q : SelectScale n e,
        linkedTree q.tree (fixed (e.span.L+3) (by omega)) a c r s ∧
        q.tree.bad = massFunction a r s n ∧ appliesToTrees.{u} q := by
  obtain ⟨e,h,d⟩ := extendFixedThree (fixed 3 le_rfl) hj K₀ M₀ hk₀ hm₀
  obtain ⟨a,c,r,s,f,g,t,N,w⟩ := selectUniform e (fixed (e.span.L+3) (by omega)) hj K₁ M₁ hk₁ hm₁
  refine ⟨e,h,d,a,c,r,s,f,g,t,N,fun n hn => ?_⟩
  obtain ⟨q,z,b⟩ := w n hn
  exact ⟨q,z,b,treeApplication q⟩

