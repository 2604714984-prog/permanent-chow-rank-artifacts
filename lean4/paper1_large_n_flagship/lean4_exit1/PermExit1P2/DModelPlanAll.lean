module

public import PermExit1P2.DModelPlan
public import PermExit1P2.DPrices
public import PermExit1P2.CrossPlan

@[expose] public section
noncomputable section
namespace Perm86.P2.Bill
open Real Filter
open scoped Topology
universe u
variable {src : P2NumericInterface} {n b : ℕ}

def finePaid (m : MomentScale src n b) :=
  m.tiny.constants.lex = Tiny.entropyRate ∧ 1 ≤ m.caps.err ∧
    ∀ d hd, Allows b n d (m.high d hd).constants m.caps.mom m.caps.err

def coarsePaid (m : CoarseScale src n) :=
  Link.readyCoarse m ∧ ∀ d hd, Allows 3 n d (m.high d hd).constants m.caps.mom m.caps.big

/- Rebuild the numeric family from the coherent returns. This retains the chosen
   long plan on the actual leaves, including its own trace constants. -/
set_option maxHeartbeats 900000 in
theorem coherentPlan (hj : JohnsonNumbers src) (R : EndPlan src → ℝ)
    (hR : ∀ e, Link.charge e ≤ R e) :
    ∃ p : NumericPlan src, Four.aligned p ∧ (∀ n h, (p.at n h).C_ret = R p.end) ∧
      (∀ n h, finePaid (p.end.base.three.fine n h)) ∧
      (∀ n h, finePaid (p.at n h).quad.sel.tree.longFine) ∧
      ∀ n h, coarsePaid (p.end.base.three.coarse rfl n h) := by
  obtain ⟨three,t₁,t₂⟩ := chargedPlans Allows allows src 3 le_rfl
  obtain ⟨e,he,ht⟩ := Four.rootPrice three hj
  obtain ⟨long,g₁,_⟩ := chargedPlans Allows allows src (e.span.L+3) (by omega)
  have b : 0 < max (2*e.base.caps.K+10) e.base.caps.read :=
    e.base.read.2.trans_le (le_max_right _ _)
  have q : 0 < openingPrice e := div_pos (mul_pos (by norm_num) b) e.order.2.2.2.1
  obtain ⟨x,y⟩ := Four.bounds q
  have cap : max 1 (quadPrice e) ≤ R e := (le_max_left _ _).trans (hR e)
  obtain ⟨a,c,i,s,v,w,h,N,hl,g⟩ := returnUniform e long hj _ _ (R e) x y
    (max_le_iff.mp cap).1 (max_le_iff.mp cap).2
  choose f hf using g
  have lim : Tendsto (planError f) atTop (𝓝 0) := by
    have k := (pickErrorLimit e h).add (endRemainderLimit e a.T (R e))
    rw [add_zero] at k
    apply k.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [planError,dite_eq_left hn]
    exact (hf n hn).price.symm
  have large : ∀ ε : ℝ, 0 < ε → ∃ B ≥ N, ∀ n ≥ B, 0 ≤ planError f n ∧ planError f n < ε := by
    intro ε hε
    obtain ⟨B,hB⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds hε))
    refine ⟨max B N,le_max_right _ _, fun n hn => ⟨?_,hB n (by omega)⟩⟩
    rw [planError,dite_eq_left (by omega : N ≤ n)]
    exact ReturnScale.nonneg _
  let p : NumericPlan src := ⟨e,N,hl,f,fun n hn => (hf n hn).same (hf N le_rfl),large⟩
  refine ⟨p,⟨ht,?_⟩,fun n hn => (hf n hn).2.2.2,?_,?_,?_⟩
  · intro n hn
    have d := (hf n hn).1
    change Four.priced (f n hn).quad.sel.tree.opening.gap
    unfold Four.priced
    rw [d.2.2.1,d.2.2.2.2.2,v,w]
    exact ⟨le_rfl,le_rfl⟩
  · change ∀ n h, finePaid (e.base.three.fine n h)
    rw [he]
    exact t₁
  · intro n hn
    have d : ∀ m hm, finePaid ((f n hn).quad.sel.tree.long.fine m hm) := by
      rw [(hf n hn).1.1]
      exact g₁
    exact d n _
  change ∀ n h, coarsePaid (e.base.three.coarse rfl n h)
  rw [he]
  exact t₂ rfl

theorem assembleWith (src : P2NumericInterface) (hj : JohnsonNumbers src) (j : Four.Johnson src)
    (R : EndPlan (Physical.withTrace src) → ℝ) (hR : ∀ e, Link.charge e ≤ R e) :
    ∃ p : NumericPlan (Physical.withTrace src), (∀ n h, (p.at n h).C_ret = R p.end) ∧
      ∃ N ≥ p.N, ∀ n ≥ N, ∃ a : LocalNumeric p n, Link.prepared.{u} a ∧
        finePaid a.all.quad.sel.tree.threeFine ∧ finePaid a.all.quad.sel.tree.longFine ∧
        coarsePaid a.coarse := by
  obtain ⟨p,k,c,u,v,w⟩ := coherentPlan (src:=Physical.withTrace src) hj R hR
  obtain ⟨o,r⟩ := Four.bothApplications.{u} (src:=Physical.withTrace src) (p:=p) j k
  obtain ⟨N,h,z⟩ := planApplication.{u} p
  have price : Ending.rate p.end < (p.at p.N le_rfl).C_ret := by
    rw [c]
    exact (lt_add_one _).trans_le ((le_max_right _ _).trans (hR _))
  obtain ⟨M,g⟩ := eventually_atTop.mp (Ending.payEventually p price)
  obtain ⟨A,q⟩ := eventually_atTop.mp (prefixEventually 3 Tiny.rate.1)
  obtain ⟨D,t⟩ := eventually_atTop.mp (prefixEventually (p.end.span.L+3) Tiny.rate.1)
  refine ⟨p,c,max (max M D) (max N A),by omega,fun n hn => ?_⟩
  obtain ⟨a,l,f,_⟩ := z n (by omega)
  have y : finePaid a.all.quad.sel.tree.threeFine :=
    u n (p.end.base.large.trans (le_max_left _ _ |>.trans a.all.quad.sel.tree.time.2))
  have e : coarsePaid a.coarse := w n
    (p.end.base.large.trans (le_max_left _ _ |>.trans a.all.quad.sel.tree.time.2))
  refine ⟨a,⟨e.1,Link.fineUsable _ (q n (by omega)),Link.fineUsable _ (t n (by omega)),
    ⟨y.1,?_⟩,r n a.large,o n _,l,f,g n (by omega) a.large⟩,y,v n a.large,e⟩
  intro K _ _ L I n2 X B bd alg law sl x
  exact tiny16 B _ bd alg law sl x a.all.quad.sel.tree.raised (q n (by omega)) y.1

theorem assembled (src : P2NumericInterface) (hj : JohnsonNumbers src) (j : Four.Johnson src) :
    ∃ p : NumericPlan (Physical.withTrace src), (∀ n h, (p.at n h).C_ret = Link.charge p.end) ∧
      ∃ N ≥ p.N, ∀ n ≥ N, ∃ a : LocalNumeric p n, Link.prepared.{u} a ∧
        finePaid a.all.quad.sel.tree.threeFine ∧ finePaid a.all.quad.sel.tree.longFine ∧
        coarsePaid a.coarse :=
  assembleWith.{u} src hj j Link.charge (fun _ => le_rfl)

end Perm86.P2.Bill
