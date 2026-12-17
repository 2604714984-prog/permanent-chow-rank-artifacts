module

public import PermExit1P1.Minimum

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


open Polynomial
theorem detSlope {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) :
    HasDerivAt (fun t : ℝ => (1 + ((Real.exp t - 1 : ℝ) : ℂ) • M).det.re) M.trace.re 0 := by
  let p := (1 + (X : ℂ[X]) • M.map C).det.divX.divX
  have h : HasDerivAt (fun z : ℂ => (1 + z • M).det) M.trace (↑(0:ℝ)) := by
    conv => enter [1,z]; rw [det_one_add_smul]
    rw [Complex.ofReal_zero]
    convert (((hasDerivAt_id' (0:ℂ)).const_mul M.trace).const_add 1).add
      ((p.hasDerivAt 0).mul ((hasDerivAt_id' (0:ℂ)).pow 2)) using 1
    norm_num
  have he := (Real.hasDerivAt_exp 0).sub_const 1
  have hh : HasDerivAt (fun x : ℝ => (1 + (x:ℂ) • M).det.re)
      M.trace.re (Real.exp 0 - 1) := by simpa using h.real_of_complex
  simpa only [Function.comp_def,Real.exp_zero,mul_one] using hh.comp 0 he

variable {N D : ℕ}

def mark (D : ℕ) (i : Fin N) : LayerOp N D :=
  diagonal fun a => if i ∈ a.val then 1 else 0

theorem changeScale (i : Fin N) (t : ℝ) (s : Fin N → ℝ) :
    scaling D (s + Pi.single i t) * scaling D (s + Pi.single i t) =
      scaling D s * scaling D s +
      ((Real.exp t - 1:ℝ):ℂ) • (scaling D s * mark D i * scaling D s) := by
  rw [scalingSquare,scalingSquare,scaling,mark,diagonal_mul_diagonal,diagonal_mul_diagonal]
  ext a b
  by_cases h : a = b
  · subst b
    rw [diagonal_apply_eq,Matrix.add_apply,diagonal_apply_eq,Matrix.smul_apply,diagonal_apply_eq,
      smul_eq_mul]
    have hw : weight (s + Pi.single i t) a.val =
        weight s a.val + if i ∈ a.val then t else 0 := by
      simp [weight, Pi.single_apply,sum_add_distrib]
    rw [hw,Real.exp_add]
    split_ifs
    · rw [mul_one,← Complex.ofReal_mul, ← Real.exp_add (weight s a.val/2), add_halves, Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
      ring
    · simp
  · simp [diagonal_apply_ne _ h]

namespace RowBasis
variable (E : RowBasis N D)

theorem designPos (s : Fin N → ℝ) : (E.design s).PosSemidef :=
  (E.gramPos s).posSemidef.inv.conjTranspose_mul_mul_same _

def delta (s : Fin N → ℝ) (i : Fin N) :=
  (E.gram s)⁻¹ * E.scaled s * mark D i * (E.scaled s)ᴴ

theorem deltaTrace (s : Fin N → ℝ) (i : Fin N) :
    (E.delta s i).trace = stars (E.design s) i := by
  rw [delta,trace_mul_cycle,← Matrix.mul_assoc,← design]
  simp [stars,Matrix.trace,mark,Matrix.mul_diagonal]

theorem changeGram (s : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    E.gram (s + Pi.single i t) = E.gram s * (1 + ((Real.exp t-1:ℝ):ℂ) • E.delta s i) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (E.gramPos s).isUnit
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, delta,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
    Matrix.one_mul]
  unfold gram scaled
  simp only [conjTranspose_mul,scalingStar]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc E.mat,changeScale,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc,add_assoc]

set_option maxHeartbeats 600000 in
theorem equalAtMin (p s : Fin N → ℝ) (hm : ∀ y, E.potential p s ≤ E.potential p y)
    (i : Fin N) : stars (E.design s) i = (p i:ℂ) := by
  let f (t : ℝ) := E.potential p (s + Pi.single i t)
  have hf : IsLocalMin f 0 := Filter.Eventually.of_forall fun t => by
    change f 0 ≤ f t
    unfold f
    rw [Pi.single_zero, add_zero]
    exact hm _
  have e : f = fun t => (E.gram s).det.re *
      (1 + ((Real.exp t-1:ℝ):ℂ) • E.delta s i).det.re * Real.exp (-(dot p s + p i*t)) := by
    funext t
    have hdot : dot p (s + Pi.single i t) = dot p s + p i*t := by
      simp [dot,Pi.single_apply,mul_add,sum_add_distrib]
    unfold f potential
    rw [changeGram, det_mul, Complex.mul_re, ← (Complex.pos_iff.mp (E.gramPos s).det_pos).2,
      zero_mul,sub_zero,hdot]
  have h := ((detSlope (E.delta s i)).const_mul (E.gram s).det.re).mul
    ((((hasDerivAt_id' (0:ℝ)).const_mul (p i)).const_add (dot p s)).neg.exp)
  rw [e] at hf
  have h0 := hf.hasDerivAt_eq_zero h
  simp only [Real.exp_zero,sub_self,Complex.ofReal_zero,zero_smul,add_zero,det_one,
    Pi.neg_apply,Complex.one_re,mul_one,mul_zero,deltaTrace] at h0
  have pos := (Complex.pos_iff.mp (E.gramPos s).det_pos).1
  have hr : (stars (E.design s) i).re = p i := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ pos.ne'
    apply mul_right_cancel₀ (Real.exp_pos (-dot p s)).ne'
    linear_combination h0
  have him : 0 ≤ stars (E.design s) i := by
    apply sum_nonneg
    intro a _
    split
    · exact (E.designPos s).diag_nonneg
    · exact le_rfl
  exact Complex.ext hr (Complex.nonneg_iff.mp him).2.symm

end RowBasis
end Perm86.P1
