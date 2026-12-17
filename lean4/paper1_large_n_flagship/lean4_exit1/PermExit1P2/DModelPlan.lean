module

public import PermExit1P2.PaidPlan

@[expose] public section
noncomputable section
namespace Perm86.P2.Bill
open Real Filter
open scoped Topology

variable (P : ℕ → ℕ → ℕ → HighConstants → ℝ → ℝ → Prop)
  (h : ∀ b d w M, 0 < M → ∃ E₀ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ E ≥ E₀, P b n d w M E)

include h

theorem bothDegrees (b : ℕ) (w : ℕ → HighConstants) (M : ℝ) (hm : 0 < M) :
    ∃ E₀ : ℝ, 1 ≤ E₀ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ E ≥ E₀, ∀ d, oddDegree d → P b n d (w d) M E := by
  obtain ⟨A,a⟩ := h b 3 (w 3) M hm
  obtain ⟨B,g⟩ := h b 5 (w 5) M hm
  refine ⟨max 1 (max A B),le_max_left _ _,?_⟩
  filter_upwards [a,g] with n i j E he d hd
  obtain ⟨_,ab⟩ := max_le_iff.mp he
  rcases hd with rfl|rfl
  · exact i E (max_le_iff.mp ab).1
  exact j E (max_le_iff.mp ab).2

/- The odd witnesses and moment ceiling are fixed before asking for the trace budget. -/
set_option maxHeartbeats 700000 in
theorem paidMoment (src : P2NumericInterface) (b : ℕ) (hb : 3 ≤ b) :
    ∃ w, ∃ v : MomentCaps, 1 ≤ v.err ∧ v.win=16 ∧
      ∀ᶠ n : ℕ in atTop, ∃ m : MomentScale src n b, m.caps = v ∧
        m.tiny.constants = tinyConstants Tiny.entropyRate ∧ highValues m.high w 0 0 ∧
        m.badRatio = badTerm (tinyConstants Tiny.entropyRate).logCap n ∧
        ∀ d hd, P b n d (m.high d hd).constants m.caps.mom m.caps.err := by
  obtain ⟨w,r⟩ := highPair src hb (Or.inr rfl) (by norm_num : (0:ℝ)<215040) 0 0
  obtain ⟨ha,hu⟩ := Tiny.entropyPositive
  let a := Tiny.entropyRate
  let A := (tinyConstants a).logCap
  have p : 0 < A := by unfold A tinyConstants a;dsimp;positivity
  let l := 4+2*A
  obtain ⟨E,gE,qE⟩ := bothDegrees P h b w l (by unfold l;positivity)
  obtain ⟨err,u,g,t⟩ := traceBound src b w l E
  let v : MomentCaps := ⟨16,l,2*(err+2),2*(err+2)+2*b+4,err,1/2⟩
  have z := ((badLimit A).add momentLimit).const_mul err
  rw [add_zero,mul_zero] at z
  refine ⟨w,v,gE.trans g,rfl,?_⟩
  filter_upwards [r,t,tinyUniform ha hu,orderReady A,
    z.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),qE] with n i j k o q qP
  choose f hf using i
  obtain ⟨a₁,h₁⟩ := k
  have e : v.badRatio a₁ = badTerm A n := by rw [MomentCaps.badRatio,h₁];rfl
  have same : commonDrift f := ⟨0,0,fun d hd => (hf d hd).2.1⟩
  have pay : ∀ d hd, P b n d (f d hd).constants v.mom v.err := by
    intro d hd
    rw [(hf d hd).1]
    exact qP err g d hd
  refine ⟨⟨f,same,a₁,v,⟨by norm_num [v],show 0 < l by unfold l;positivity,
    show 0 < 2*(err+2) by positivity,u,by norm_num [v],le_rfl⟩,?_,?_,?_,
    by norm_num [v],by norm_num,⟨?_,le_rfl⟩,?_⟩,rfl,h₁,
    fun d hd => ⟨(hf d hd).1,(hf d hd).2.1⟩,e,pay⟩
  · intro d hd
    unfold HighScale.trace
    rw [(hf d hd).1]
    exact j d hd
  · intro d hd
    dsimp only
    rw [(hf d hd).1]
    exact (hf d hd).2.2
  · rw [h₁]
    exact o
  · rw [e]
    change err*(badTerm A n+momentError n) < 1/2 at q
    unfold momentError at q
    simp only [← add_assoc] at q
    exact q.le
  · have hp := a₁.logCap.1
    change 0 < (2*(err+2)+2)/a₁.constants.lex
    positivity

theorem paidCoarse (src : P2NumericInterface) (b : ℕ) :
    ∃ w, ∃ v : CoarseCaps, ∀ᶠ n : ℕ in atTop, ∃ m : CoarseScale src n,
      m.caps = v ∧ highValues m.high w 0 0 ∧ Link.readyCoarse m ∧
      ∀ d hd, P b n d (m.high d hd).constants m.caps.mom m.caps.big := by
  obtain ⟨w,s,r⟩ := Link.highPaid src (b:=3) le_rfl (Or.inl rfl)
    (by norm_num : (0:ℝ)<215040) 0 0
  obtain ⟨E,_,qE⟩ := bothDegrees P h b w 4 (by norm_num)
  obtain ⟨err,u,g,t⟩ := traceBound src 3 w 4 (E/4)
  let v : CoarseCaps := ⟨16,4,4*err⟩
  have z := coarseLimit.const_mul (4*err)
  rw [mul_zero] at z
  refine ⟨w,v,?_⟩
  filter_upwards [prefixEventually 3 (by norm_num : (0:ℝ)<1/32),r,t,coarseReady,coarseTail,
    z.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),qE] with n a i j k o q qP
  choose f hf using i
  have pay : ∀ d hd, P b n d (f d hd).constants v.mom v.big := by
    intro d hd
    rw [(hf d hd).1]
    exact qP (4*err) (by linarith) d hd
  refine ⟨⟨k.1,f,⟨0,0,fun d hd => (hf d hd).2.1⟩,v,⟨by norm_num [v],by norm_num [v],
    show 0 < 4*err by positivity,k.2,?_⟩,q.le,o⟩,rfl,(fun d hd => ⟨(hf d hd).1,(hf d hd).2.1⟩),?_,pay⟩
  swap
  · intro d hd
    exact ⟨⟨a,(driftStar_bounds 3 0 0).1.trans_eq (hf d hd).2.1.symm,
      fun _ => by rw [(hf d hd).1,s]⟩,by rw [(hf d hd).1];exact (hf d hd).2.2,rfl⟩
  intro d hd
  unfold HighScale.trace
  rw [(hf d hd).1]
  exact ⟨(j d hd).1,mul_le_mul_of_nonneg_left (j d hd).2 (by norm_num)⟩

theorem chargedPlans (src : P2NumericInterface) (b : ℕ) (hb : 3 ≤ b) :
    ∃ p : FixedDegreePlan src b hb,
      (∀ n hn, let m := p.fine n hn
        m.tiny.constants.lex = Tiny.entropyRate ∧ 1 ≤ m.caps.err ∧
          ∀ d hd, P b n d (m.high d hd).constants m.caps.mom m.caps.err) ∧
      ∀ h3 n hn, let m := p.coarse h3 n hn
        Link.readyCoarse m ∧ ∀ d hd, P b n d (m.high d hd).constants m.caps.mom m.caps.big := by
  obtain ⟨w,v,u,_,a⟩ := paidMoment P h src b hb
  obtain ⟨w',v',a'⟩ := paidCoarse P h src b
  obtain ⟨m,t⟩ := eventually_atTop.mp a
  obtain ⟨m',t'⟩ := eventually_atTop.mp a'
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
      exact ⟨r.1.trans s.1.symm,r.2.1.same s.2.1⟩
    limit := fun ε he => by
      obtain ⟨M,H⟩ := eventually_atTop.mp
        ((badLimit (tinyConstants Tiny.entropyRate).logCap).eventually (gt_mem_nhds he))
      refine ⟨max N M,le_max_left _ _,fun n hn => ?_⟩
      exact (hf n (l.trans ((le_max_left _ _).trans hn))).2.2.2.1.trans_le (H n (by omega)).le }
  refine ⟨p,fun n hn => ?_,fun _ n hn => ?_⟩
  · have e := hf n (l.trans hn)
    exact ⟨congrArg TinyConstants.lex e.2.1,u.trans_eq (congrArg MomentCaps.err e.1).symm,e.2.2.2.2⟩
  exact (hg n (l'.trans hn)).2.2

end Perm86.P2.Bill
