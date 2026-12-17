module

public import PermExit1P2.DOutPrice

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Filter
open scoped Topology
variable {src : P2NumericInterface} {z : EndPlan src} {n : ℕ}

def timePortion (O n : ℕ) := (↑(O+trialLimit n:ℕ):ℝ)/n

def tailBound (n : ℕ) := 4*((n:ℝ)^2*exp (-2*power n 1 3))

def payEnvelope (z : EndPlan src) (O : ℕ) (C : ℝ) (n : ℕ) :=
  let p := timePortion O n
  16*p*z.base.caps.read + p*(6*(1+16*p)*(2*z.base.caps.K+20)) +
    16*p*unitCost z*siteBudget z +
    (1+16*p)*(4*z.quadratic.trace*z.span.ζ+C*logProducts n+2*tailBound n)/2

theorem paymentBound (r : ReturnScale n z) (C : ℝ) :
    combined r C ≤ payEnvelope z r.quad.sel.tree.opening.data.T C n := by
  have ht : 1 ≤ r.quad.T := r.quad.sel.tree.opening.length.1.trans (Nat.le_add_right _ _)
  have h₁ : 2*(r.quad.T+r.quad.hMax) ≤ n := r.quad.size.2.2
  have h₂ : n*r.exception ≤ tailBound n := tailEstimate ht (by omega : r.quad.T+r.quad.hMax ≤ n)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by unfold distortion;positivity : 0 ≤ 1+distortion r)
  unfold combined readBill stepBill payEnvelope timePortion gapBill
  dsimp only
  change _ ≤ 16*((r.quad.T:ℝ)/n)*z.base.caps.read +
    ((r.quad.T:ℝ)/n)*(6*(1+16*((r.quad.T:ℝ)/n))*(2*z.base.caps.K+20)) +
    16*((r.quad.T:ℝ)/n)*unitCost z*siteBudget z +
    (1+16*((r.quad.T:ℝ)/n))*(4*z.quadratic.trace*z.span.ζ+C*logProducts n+2*tailBound n)/2
  unfold distortion at h₃ ⊢
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₃]

theorem portionLimit (z : EndPlan src) (O : ℕ) :
    Tendsto (timePortion O) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (timeLimit z O)
  · filter_upwards with n
    unfold timePortion
    positivity
  filter_upwards with n
  dsimp only [timePortion]
  exact div_le_div_of_nonneg_right (by
    apply le_add_of_le_of_nonneg _ zero_le_one
    exact le_add_of_nonneg_right (by positivity)) (by positivity)

theorem paymentLimit (z : EndPlan src) (O : ℕ) (C : ℝ) :
    Tendsto (payEnvelope z O C) atTop (𝓝 (2*z.quadratic.trace*z.span.ζ)) := by
  have a := portionLimit z O
  have b := a.const_mul 16
  have u := (b.const_add 1).const_mul 6
  have c := (b.mul_const z.base.caps.read).add (a.mul (u.mul_const (2*z.base.caps.K+20)))
  have d := c.add ((b.mul_const (unitCost z)).mul_const (siteBudget z))
  have e := ((logProductsLimit.const_mul C).const_add
    (4*z.quadratic.trace*z.span.ζ)).add ((show Tendsto tailBound atTop (𝓝 0)
    from tailEnvelopeLimit).const_mul 2)
  have g := d.add (((b.const_add 1).mul e).div_const 2)
  simp only [mul_zero,zero_mul,zero_add,add_zero,one_mul] at g
  rw [show 4*z.quadratic.trace*z.span.ζ/2=2*z.quadratic.trace*z.span.ζ by ring] at g
  exact g

theorem strictRoom (z : EndPlan src) : 2*z.quadratic.trace*z.span.ζ < z.quadratic.cost*√z.span.ζ := by
  have a := z.order.2.2.2.1
  have b := z.order.2.2.2.2
  have c := z.trace.2.2
  have g : z.span.ζ ≤ √z.span.ζ := (Real.le_sqrt a.le a.le).mpr (by nlinarith)
  linarith only [mul_le_mul_of_nonneg_left g c.le,
    mul_le_mul_of_nonneg_right z.trace.2.1 (Real.sqrt_nonneg z.span.ζ),mul_pos c a]

theorem paymentEventually (p : NumericPlan src) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : p.N ≤ n, finalPayment (p.at n h) C := by
  let O := (p.at p.N le_rfl).quad.sel.tree.opening.data.T
  have a := (portionLimit p.end O).const_mul 16
  rw [mul_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds zero_lt_one),
    (paymentLimit p.end O C).eventually (gt_mem_nhds (strictRoom p.end))] with n hn hq h
  have eq : (p.at n h).quad.sel.tree.opening.data.T = O :=
    congrArg OpeningData.T (p.uniform n h).2.2.2.1
  constructor
  · unfold distortion QuadScale.T TreeScale.T
    rw [eq,mul_div_assoc]
    exact hn.le
  refine (paymentBound _ _).trans ?_
  rw [eq]
  exact hq.le
