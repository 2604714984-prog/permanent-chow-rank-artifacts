module

public import PermExit1P2.ReservePlan

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter
open scoped Topology

theorem repinReady {ρ k n : ℝ} (hp : 0 < ρ) (hq : ρ < 1) (hk : 1 < k)
    (hn : 0 < n) (h : ρ*n/4 ≤ k-1) (U : ℝ) (hu : U ∈ Set.Icc 0 (ρ^2/100)) :
    2*U/k ≤ 8*U/(ρ*(k-1)) ∧ 8*U/(ρ*(k-1)) ≤ 32*U/(ρ^2*n) ∧
      32*U/(ρ^2*n) ≤ 8/(25*n) := by
  have pk : 0 < k := by linarith
  have pd := sub_pos.mpr hk
  refine ⟨(div_le_div_iff₀ pk (by positivity)).mpr ?_,
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_,
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_⟩
  · have d : ρ*(k-1) ≤ 4*k := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left d hu.1]
  · linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hu.1 hp.le)]
  · linarith only [mul_le_mul_of_nonneg_left hu.2 hn.le]

theorem MomentScale.budget {n b : ℕ} (a : MomentScale src n b) : BudgetCaps a := by
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have h := a.tiny.subboard.1;omega)
  have h : 2*(b:ℝ)+4 ≤ a.caps.K := by linarith [a.positive.2.2.1,a.positive.2.2.2.2.2]
  unfold BudgetCaps
  rw [← add_div]
  exact ⟨div_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) b]) p.le,h,
    div_pos (by linarith [Nat.cast_nonneg (α:=ℝ) b]) p⟩

def linkedTree {n : ℕ} {e : EndPlan src} (t : TreeScale n e)
    (p : FixedDegreePlan src (e.span.L+3) (by omega))
    (a : OpeningData) (c : FourConstants) (r : RaisedRates) (s : SampleRates) :=
  t.long = p ∧ t.opening.data = a ∧ t.opening.gap.constants = c ∧
  t.rates = r ∧ t.raised.rates = s ∧ t.opening.data.C = openingPrice e

def massFunction (a : OpeningData) (r : RaisedRates) (s : SampleRates) (n : ℕ) :=
  s.error n r.rate * (r.rate^(2^a.T-1:ℕ))⁻¹ / r.stop

theorem treeUniform (e : EndPlan src) (p : FixedDegreePlan src (e.span.L+3) (by omega))
    (hj : JohnsonNumbers src) (K M : ℝ) (hk : 0 < K) (hm : 1 ≤ M) :
    ∃ a, ∃ c : FourConstants, ∃ r s, c.K = K ∧ c.mix = M ∧ Tendsto (massFunction a r s) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∃ f : TreeScale n e, linkedTree f p a c r s := by
  obtain ⟨a,c,ck,cm,price,N,op⟩ := openingUniform e hj K M hk hm
  obtain ⟨r,hr⟩ := raisedChoice e
  have hr' := hr.2.2.2.2.1
  have hr'' : r.ρ < 1 := by
    obtain ⟨_,_,b,d,_⟩ := hr
    nlinarith [e.order.2.2.1]
  have hrate : 0 < r.rate := by linarith [hr.1,hr.2.1,hr.2.2.1]
  obtain ⟨s,g,N₀,ready⟩ := sampleUniform hrate hr.2.2.2.1
  obtain ⟨N₁,_,h₁⟩ := e.base.three.eventualDiscount a.T
  obtain ⟨N₂,_,h₂⟩ := p.eventualDiscount a.T
  refine ⟨a,c,r,s,ck,cm,?_,?_⟩
  · unfold massFunction
    simpa only [zero_mul,zero_div] using
      (g.mul_const (r.rate^(2^a.T-1:ℕ))⁻¹).div_const r.stop
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop N₀,eventually_ge_atTop N₁,
    eventually_ge_atTop N₂,eventually_ge_atTop (max e.base.N p.N),
    reserveReady r hr' hr'' a.T e.span.L] with n hn h₀ u v w b
  obtain ⟨o,ho,hc⟩ := op n hn
  obtain ⟨z,hz⟩ := ready n h₀
  rw [← ho] at b
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := z.head.1;omega)
  refine ⟨⟨o,p,r,hr,z,⟨b.1,w⟩,b.2,?_,?_,⟨MomentScale.budget _,MomentScale.budget _⟩⟩,
    rfl,ho,hc,rfl,hz,(congrArg OpeningData.C ho).trans price⟩
  · exact repinReady hr' hr'' (by exact_mod_cast b.2.1) hn' b.2.2.1
  · dsimp only
    rw [← ho] at h₁ h₂
    exact ⟨(h₁ n u (e.base.large.trans (max_le_iff.mp w).1)).2.2.2,(h₂ n v (max_le_iff.mp w).2).2.2.2⟩

