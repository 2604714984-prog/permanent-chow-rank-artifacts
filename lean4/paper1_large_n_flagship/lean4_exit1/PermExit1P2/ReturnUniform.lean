module

public import PermExit1P2.Remainder

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter
open scoped Topology
variable {e : EndPlan src} {n : ℕ}

def coherent (r : ReturnScale n e) (p : FixedDegreePlan src (e.span.L+3) (by omega))
    (a : OpeningData) (c : FourConstants) (x : RaisedRates) (s : SampleRates) (C : ℝ) :=
  linkedTree r.quad.sel.tree p a c x s ∧ r.quad.sel.tree.bad = massFunction a x s n ∧
  r.quad.C_quad = quadPrice e ∧ r.C_ret = C

theorem returnUniform (e : EndPlan src) (p : FixedDegreePlan src (e.span.L+3) (by omega))
    (hj : JohnsonNumbers src) (K M C : ℝ) (hk : 0 < K) (hm : 1 ≤ M) (hc : 1 ≤ C)
    (cap : quadPrice e ≤ C) :
    ∃ a, ∃ c : FourConstants, ∃ x s, c.K = K ∧ c.mix = M ∧
      Tendsto (massFunction a x s) atTop (𝓝 0) ∧
      ∃ N ≥ max 3 e.base.N, ∀ n ≥ N, ∃ r : ReturnScale n e, coherent r p a c x s C := by
  obtain ⟨a,c,x,s,u,v,h,N,g⟩ := quadUniform e p hj K M hk hm
  obtain ⟨N',y⟩ := eventually_atTop.mp (quadEventually e a.T)
  refine ⟨a,c,x,s,u,v,h,max (max 3 e.base.N) (max N (max N' e.traceStart)),le_max_left _ _,
    fun n hn => ?_⟩
  obtain ⟨q,f,b,d⟩ := g n (by omega)
  have l := y n (by omega)
  rw [← f.2.1] at l
  obtain ⟨r,hr,t⟩ := makeReturn q l (by omega) C hc (d.trans_le cap)
  refine ⟨r,?_⟩
  unfold coherent
  rw [hr]
  exact ⟨f,b,d,t⟩

variable {p : FixedDegreePlan src (e.span.L+3) (by omega)}
    {a : OpeningData} {c : FourConstants} {x : RaisedRates} {s : SampleRates} {C : ℝ}

theorem coherent.same {m : ℕ} {r : ReturnScale n e} {z : ReturnScale m e}
    (h : coherent r p a c x s C) (g : coherent z p a c x s C) : sameReturns r z := by
  obtain ⟨⟨d,f,j,t,y,_⟩,_,u,v⟩ := h
  obtain ⟨⟨d',f',j',t',y',_⟩,_,u',v'⟩ := g
  exact ⟨d.trans d'.symm,t.trans t'.symm,y.trans y'.symm,f.trans f'.symm,
    j.trans j'.symm,u.trans u'.symm,v.trans v'.symm⟩

theorem coherent.price {r : ReturnScale n e} (h : coherent r p a c x s C) :
    r.quad.sel.tree.selectionError+r.residual =
      pickError e a x s n+endRemainder e a.T C n := by
  have t : r.quad.T = a.T+trialLimit n := by
    unfold QuadScale.T TreeScale.T
    rw [h.1.2.1]
  unfold TreeScale.selectionError ReturnScale.residual ReturnScale.exception QuadScale.hMax
  rw [h.2.1,t,h.2.2.2]
  unfold pickError endRemainder logProducts
  simp only [add_assoc]

