module

public import PermExit1P2.QuadBuild

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter Quad
open scoped Topology
universe u

def appliesToLeaves {n : ℕ} {e : EndPlan src} (q : QuadScale n e) : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n) (I : P2BridgeInterface K n)
    (n2 : 2 ≤ n) (A : LocalInput I L n2) (B : StrictMax A) (tree : ReadTree A B q.sel.tree.config),
    ColumnLaws I L → Nested L A.J → SquareProduct I →
    ∀ (ξ : Flags n) (t : ℕ), t ≤ q.T → ∀ v, (tree.flow ξ).reached t v →
      QuadConclusion q tree ξ t v

theorem quadUniform (e : EndPlan src) (p : FixedDegreePlan src (e.span.L+3) (by omega))
    (hj : JohnsonNumbers src) (K M : ℝ) (hk : 0 < K) (hm : 1 ≤ M) :
    ∃ a, ∃ c : FourConstants, ∃ r s, c.K = K ∧ c.mix = M ∧
      Tendsto (massFunction a r s) atTop (𝓝 0) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ q : QuadScale n e, linkedTree q.sel.tree p a c r s ∧
        q.sel.tree.bad = massFunction a r s n ∧ q.C_quad = quadPrice e := by
  obtain ⟨a,c,r,s,u,v,h,N,g⟩ := selectUniform e p hj K M hk hm
  refine ⟨a,c,r,s,u,v,h,eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop N,quadEventually e a.T] with n hn t
  obtain ⟨f,hf,hb⟩ := g n hn
  rw [← hf.2.1] at t
  obtain ⟨q,hq,y⟩ := makeQuad f t
  exact ⟨q,hq.symm ▸ hf,by rw [hq,hb],y⟩

theorem uniformLeaves (e : EndPlan src) (p : FixedDegreePlan src (e.span.L+3) (by omega))
    (hj : JohnsonNumbers src) (K M : ℝ) (hk : 0 < K) (hm : 1 ≤ M) :
    ∃ a, ∃ c : FourConstants, ∃ r s, c.K = K ∧ c.mix = M ∧
      Tendsto (massFunction a r s) atTop (𝓝 0) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ q : QuadScale n e, linkedTree q.sel.tree p a c r s ∧
        q.sel.tree.bad = massFunction a r s n ∧ q.C_quad = quadPrice e ∧
        appliesToTrees.{u} q.sel ∧ appliesToLeaves.{u} q := by
  obtain ⟨a,c,r,s,u,v,h,N,g⟩ := quadUniform e p hj K M hk hm
  refine ⟨a,c,r,s,u,v,h,N,fun n hn => ?_⟩
  obtain ⟨q,hq,hb,hc⟩ := g n hn
  exact ⟨q,hq,hb,hc,treeApplication _,fun _ _ _ _ _ _ _ _ tree => finalQuad40 q tree⟩

