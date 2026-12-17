module

public import PermExit1P2.Interval
public import PermExit1P2.SetLimit

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter
open scoped Topology

variable {e : EndPlan src} {n : ℕ}

theorem EndPlan.score (e : EndPlan src) : 0 ≤ e.span.excess := by
  have p : 0 < e.span.rate := by linarith [e.order.2.1]
  unfold SpanChoice.excess
  rw [sub_nonneg,le_div_iff₀ p,one_mul]
  apply le_trans (show e.span.rate ≤ 1-e.span.rate by linarith [e.order.2.2.1])
  exact le_mul_of_one_le_left (by linarith [e.order.2.2.1])
    (le_add_of_nonneg_right (by positivity))

theorem TreeScale.badPositive (r : TreeScale n e) : 0 ≤ r.bad := by
  have a := r.raised.order.1
  have b := r.raised.order.2.1
  have h : 0 < log (r.raised.rates.y / r.rates.rate) := log_pos ((one_lt_div a).mpr b)
  have d := r.raised.positive.1
  have f := sub_pos.mpr r.raised.positive.2
  unfold TreeScale.bad SampleScale.error SampleRates.error RaisedRates.stop
  positivity

theorem selectReady (r : TreeScale n e) (b : r.bad < 1/2)
    (g : r.opening.data.T ≤ firstTrial n ∧ 1 ≤ firstTrial n ∧ firstTrial n < trialLimit n ∧
      log n/40 ≤ ∑ i ∈ Ico (firstTrial n) (trialLimit n), 1/(i:ℝ) ∧ 0 < log n/40) :
    ∃ q : SelectScale n e, q.tree = r := by
  refine ⟨⟨r,g.2,⟨r.badPositive,b⟩,e.score,?_⟩,rfl⟩
  intro t ht
  obtain ⟨a,d⟩ := mem_Ico.mp ht
  have pt : (0:ℝ) < t := by exact_mod_cast (g.2.1.trans a)
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := r.time.1;omega)
  have l : (r.opening.data.T:ℝ) ≤ t := by exact_mod_cast g.1.trans a
  refine ⟨(div_le_iff₀ pt).mpr (by linarith),?_,by positivity,?_⟩
  · have f := e.score
    have h := r.badPositive
    have j : 0 < e.span.rate := by linarith [e.order.2.1]
    have k := e.base.read.2
    have u : 0 < 1-r.bad := by linarith
    unfold TreeScale.selectionError
    positivity
  · have hi : (t:ℝ) ≤ trialLimit n := by exact_mod_cast d.le
    rw [div_le_iff₀ pn,power,← Real.rpow_add_one pn.ne',show (-3:ℝ)/20+1=17/20 by norm_num]
    exact hi.trans (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^(17/20:ℝ)))

theorem selectUniform (e : EndPlan src) (p : FixedDegreePlan src (e.span.L+3) (by omega))
    (hj : JohnsonNumbers src) (K M : ℝ) (hk : 0 < K) (hm : 1 ≤ M) :
    ∃ a, ∃ c : FourConstants, ∃ r s, c.K = K ∧ c.mix = M ∧
      Tendsto (massFunction a r s) atTop (𝓝 0) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∃ f : SelectScale n e, linkedTree f.tree p a c r s ∧
        f.tree.bad = massFunction a r s n := by
  obtain ⟨a,c,r,s,u,v,h,g⟩ := treeUniform e p hj K M hk hm
  refine ⟨a,c,r,s,u,v,h,eventually_atTop.mp ?_⟩
  filter_upwards [g,trialRoom a.T,h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with n hn ht hb
  obtain ⟨f,hf⟩ := hn
  have he : f.bad = massFunction a r s n := by
    unfold TreeScale.bad SampleScale.error massFunction
    rw [hf.2.1,hf.2.2.2.2.1,hf.2.2.2.1]
  rw [← hf.2.1] at ht
  obtain ⟨q,hq⟩ := selectReady f (he.trans_lt hb) ht
  exact ⟨q,hq.symm ▸ hf,by rw [hq,he]⟩

