module

public import PermExit1P2.ReturnReady

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter
open scoped Topology
variable {e : EndPlan src} {n : ℕ}

theorem makeReturn (q : QuadScale n e) (a : quadReady e n q.T)
    (fixed : e.traceStart ≤ n) (C : ℝ) (hc : 1 ≤ C) (hq : q.C_quad ≤ C) :
    ∃ r : ReturnScale n e, r.quad = q ∧ r.C_ret = C := by
  have v := Ratio.wideSmall a.1 e.order.1
  have p : 0 ≤ power n 3 4 := by unfold power;positivity
  have h : 1000*(q.hMax:ℝ)+1000*q.T ≤ n := by
    unfold QuadScale.hMax
    linarith [Nat.cast_nonneg (α:=ℝ) e.span.L,Nat.cast_nonneg (α:=ℝ) q.T]
  have t := Nat.cast_nonneg (α:=ℝ) q.T
  have b := Nat.cast_nonneg (α:=ℝ) q.hMax
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by
    have := q.sel.tree.raised.head.1;omega)
  have pn : (0:ℝ)<n := by linarith
  have g := shortChange (T:=q.T) pn (by linarith)
  have hp := q.sel.tree.raised.logHuge
  have hz := e.order.2.2.2.1
  have hs := e.order.2.2.2.2
  refine ⟨⟨q,⟨fixed,?_,?_⟩,returnWeights a.1 e.order.1,⟨g.1,g.2,?_⟩,
    normalReady a.1 e.order.1 hn,⟨hz,hs,?_⟩,C,hc,hq⟩,rfl,rfl⟩
  · have f : 2 < (↑⌈log n⌉₊:ℝ) := by linarith [Nat.le_ceil (log n)]
    have hh : 2 < ⌈log n⌉₊ := by exact_mod_cast f
    unfold coarseOrder
    omega
  · unfold coarseOrder
    push_cast
    have a := Nat.ceil_lt_add_one (by linarith : 0 ≤ log n)
    linarith [mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr hn) (show 0 ≤ log n by linarith)]
  · have l : 16*(q.hMax:ℝ)/n ≤ 1/4 := (div_le_iff₀ pn).mpr (by linarith)
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl 1) l) 2).trans (by norm_num)
  · have d := e.trace.2.2
    have v : e.span.ζ ≤ √e.span.ζ := (Real.le_sqrt hz.le hz.le).mpr (by nlinarith)
    linarith only [mul_le_mul_of_nonneg_left v d.le,mul_le_mul_of_nonneg_right e.trace.2.1
      (Real.sqrt_nonneg e.span.ζ),mul_pos d hz]

