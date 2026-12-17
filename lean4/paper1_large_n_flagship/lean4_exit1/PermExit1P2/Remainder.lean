module

public import PermExit1P2.ReturnLimits

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter
open scoped Topology
variable {e : EndPlan src} {n : ℕ}

theorem endRemainderLimit (e : EndPlan src) (O : ℕ) (C : ℝ) :
    Tendsto (endRemainder e O C) atTop (𝓝 0) := by
  let f := fun n : ℕ => let T := O+trialLimit n
                        (n:ℝ)*tailCap n T (maxPattern e T)
  have a : Tendsto f atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tailEnvelopeLimit
    · filter_upwards with n
      unfold f tailCap
      dsimp only
      positivity
    filter_upwards [quadEventually e O,eventually_ge_atTop 1] with n hn h
    have u := Ratio.wideSmall hn.1 e.order.1
    let T := O+trialLimit n
    have v : 1 ≤ trialLimit n := (Nat.le_floor_iff (by unfold power;positivity :
      0 ≤ power n 17 20)).mpr (by
        rw [Nat.cast_one]
        exact Real.one_le_rpow (by exact_mod_cast h) (by norm_num))
    have b : 0 ≤ power n 3 4 := by unfold power;positivity
    have l : T+maxPattern e T ≤ n := by
      have g : (T:ℝ)+maxPattern e T ≤ n := by
        change 1000*(_+_+2*(T:ℝ)+_+maxPattern e T) ≤ n at u
        linarith [Nat.cast_nonneg (α:=ℝ) (maxPattern e T),
          Nat.cast_nonneg (α:=ℝ) T,Nat.cast_nonneg (α:=ℝ) e.span.L]
      exact_mod_cast g
    exact tailEstimate (by unfold T;omega : 1 ≤ T) l
  have b : Tendsto (fun n : ℕ => 1/√(log n)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have g := (((a.add (timeLimit e O)).add b).add logProductsLimit).const_mul C
  unfold endRemainder logProducts
  simpa only [zero_add,mul_zero,f,logProducts] using g

def pickError (e : EndPlan src) (a : OpeningData) (r : RaisedRates) (s : SampleRates) (n : ℕ) :=
  (40*e.base.caps.read/(e.span.rate*√(log n))+
    e.base.caps.read*(1+e.span.excess)*massFunction a r s n)/(1-massFunction a r s n)

theorem pickErrorLimit (e : EndPlan src) {a r s} (h : Tendsto (massFunction a r s) atTop (𝓝 0)) :
    Tendsto (pickError e a r s) atTop (𝓝 0) := by
  have b : Tendsto (fun n : ℕ => (√(log n))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have d : Tendsto (fun n => 1-massFunction a r s n) atTop (𝓝 (1-0)) := tendsto_const_nhds.sub h
  have g := ((b.const_mul (40*e.base.caps.read/e.span.rate)).add
    (h.const_mul (e.base.caps.read*(1+e.span.excess)))).div d (by norm_num)
  simp only [mul_zero,zero_add,zero_div] at g
  apply g.congr'
  filter_upwards with n
  change (40*e.base.caps.read/e.span.rate*(√(log n))⁻¹+
    e.base.caps.read*(1+e.span.excess)*massFunction a r s n)/(1-massFunction a r s n) = _
  unfold pickError
  rw [← div_eq_mul_inv,div_div]

theorem ReturnScale.nonneg (r : ReturnScale n e) :
    0 ≤ r.quad.sel.tree.selectionError+r.residual := by
  have a := r.quad.sel.interval.2.1
  have b := (r.quad.sel.subsetCap _ (mem_Ico.mpr ⟨le_rfl,a⟩)).2.1
  have p : 0 < r.C_ret := lt_of_lt_of_le zero_lt_one r.positive.1
  have h : 0 < log n := by linarith [r.quad.sel.tree.raised.logHuge]
  apply add_nonneg b
  unfold ReturnScale.residual ReturnScale.exception tailCap power
  positivity

