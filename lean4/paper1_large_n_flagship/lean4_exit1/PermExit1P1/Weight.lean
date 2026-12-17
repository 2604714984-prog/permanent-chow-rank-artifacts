module

public import PermExit1P1.Flip

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N j : ℕ} {P B : LayerOp N j} {p : ℝ}

theorem weightPositive (hp : Projector P) (h : p ∈ Set.Icc (0:ℝ) 1) (e : Signs N) :
    0 ≤ weightAt P p e := by
  have ht := ((restrictPositive (q := j) h e).conjTranspose_mul_mul_same P).trace_nonneg
  rw [hp.1,trace_mul_cycle,hp.2] at ht
  rw [weightAt,normalized,← Complex.ofReal_natCast,Complex.div_ofReal_re]
  exact div_nonneg (Complex.nonneg_iff.mp ht).1 (by positivity)

theorem weightTotal (hp : Projector P) (p : ℝ) :
    ∑ e, weightAt P p e = densityOf P.mulVecLin.range := by
  unfold weightAt normalized densityOf
  rw [← show ∀ f : Signs N → ℂ, (∑ i, f i).re = ∑ i, (f i).re from
    fun f => map_sum Complex.reCLM f _,← Finset.sum_div,← trace_sum,← Finset.mul_sum,
    restrictedMean,mul_one,projectionTrace hp.2,← Complex.ofReal_natCast,
    ← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]
  rfl

theorem weightSub (P B : LayerOp N j) (p : ℝ) (e : Signs N) :
    weightAt (P-B) p e = weightAt P p e - weightAt B p e := by
  simp only [weightAt,sub_mul,normalized,trace_sub,sub_div,Complex.sub_re]

theorem weightBound (hp : Projector P) (hj : j ≤ N) (h : p ∈ Set.Icc (0:ℝ) 1)
    (he : (N:ℝ)*p = j) (e : Signs N) :
    weightAt P p e ≤ ((N:ℝ)+1)*atom N := by
  have h1 := weightPositive hp.compl h e
  rw [weightSub] at h1
  refine (sub_nonneg.mp h1).trans ?_
  have hn : (0:ℝ) < N.choose j := by exact_mod_cast Nat.choose_pos hj
  rw [weightAt,one_mul,normalized,← Complex.ofReal_natCast,Complex.div_ofReal_re,
      div_le_iff₀ hn,mul_comm]
  rw [← mul_assoc]
  exact restrictedTrace hj h he e

end Perm86.P1
