module

public import PermExit1P2.MomPlan

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}
open Filter
open scoped Topology

variable {b : ℕ} {C a : ℝ}

theorem coarseUniform (src : P2NumericInterface) (hC : 0 < C) (x y E : ℝ) :
    ∃ w, ∃ v : CoarseCaps, E ≤ v.big ∧ ∀ᶠ n : ℕ in atTop, ∃ m : CoarseScale src n,
      m.caps = v ∧ highValues m.high w x y := by
  obtain ⟨w,r⟩ := highPair src (b:=3) le_rfl (Or.inl rfl) hC x y
  obtain ⟨err,u,g,t⟩ := traceBound src 3 w 4 (E/4)
  let v : CoarseCaps := ⟨16,4,4*err⟩
  have h := coarseLimit.const_mul (4*err)
  rw [mul_zero] at h
  refine ⟨w,v,show E ≤ 4*err by linarith,?_⟩
  filter_upwards [r,t,coarseReady,coarseTail,
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n i j k o q
  choose f hf using i
  refine ⟨⟨k.1,f,⟨x,y,fun d hd => (hf d hd).2.1⟩,v,⟨by norm_num [v],by norm_num [v],
    show 0 < 4*err by positivity,k.2,?_⟩,q.le,o⟩,rfl,fun d hd => ⟨(hf d hd).1,(hf d hd).2.1⟩⟩
  intro d hd
  unfold HighScale.trace
  rw [(hf d hd).1]
  exact ⟨(j d hd).1,mul_le_mul_of_nonneg_left (j d hd).2 (by norm_num)⟩

theorem fixedUniform (src : P2NumericInterface) (hb : 3 ≤ b) (hC : 0 < C)
    (ha : 0 < a) (hu : a ≤ 1) (x y E : ℝ) :
    ∃ p : FixedDegreePlan src b hb,
      (∀ n hn, E ≤ (p.fine n hn).caps.err ∧ (p.fine n hn).tiny.constants.lex = a ∧
        (p.fine n hn).drift = driftStar b x y) ∧
      (∀ e n hn, E ≤ (p.coarse e n hn).caps.big) := by
  obtain ⟨w,v,u,h⟩ := momentUniform src hb hC ha hu x y E
  obtain ⟨w',v',u',h'⟩ := coarseUniform src hC x y E
  obtain ⟨m,t⟩ := eventually_atTop.mp h
  obtain ⟨m',t'⟩ := eventually_atTop.mp h'
  choose f hf using t
  choose g hg using t'
  let N := max 3 (max m m')
  have l : m ≤ N := by unfold N;omega
  have l' : m' ≤ N := by unfold N;omega
  let p : FixedDegreePlan src b hb := {
    N := N
    large := le_max_left _ _
    fine := fun n hn => f n (l.trans hn)
    coarse := fun _ n hn => g n (l'.trans hn)
    uniform := fun n k hn hk => by
      have r := hf n (l.trans hn)
      have s := hf k (l.trans hk)
      exact ⟨r.1.trans s.1.symm,r.2.1.trans s.2.1.symm,r.2.2.1.same s.2.2.1⟩
    uniformCoarse := fun _ n k hn hk => by
      have r := hg n (l'.trans hn)
      have s := hg k (l'.trans hk)
      exact ⟨r.1.trans s.1.symm,r.2.same s.2⟩
    limit := fun ε he => by
      obtain ⟨M,H⟩ := eventually_atTop.mp
        ((badLimit (tinyConstants a).logCap).eventually (gt_mem_nhds he))
      refine ⟨max N M,le_max_left _ _,fun n hn => ?_⟩
      exact (hf n (l.trans ((le_max_left _ _).trans hn))).2.2.2.trans_le (H n (by omega)).le }
  refine ⟨p,fun n hn => ?_,fun _ n hn => ?_⟩
  · have e := hf n (l.trans hn)
    exact ⟨u.trans_eq (congrArg MomentCaps.err e.1).symm,congrArg TinyConstants.lex e.2.1,(e.2.2.1 3 (Or.inl rfl)).2⟩
  exact u'.trans_eq (congrArg CoarseCaps.big (hg n (l'.trans hn)).1).symm

