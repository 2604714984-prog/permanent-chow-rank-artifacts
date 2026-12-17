module

public import PermExit1P1.Transfer

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


open Polynomial

theorem minorBound {m : Type} [DecidableEq m] [Fintype m] {M : Matrix m m ℂ}
    (h : M.PosSemidef) (I : Finset m) :
    (M.submatrix (Subtype.val : I → m) Subtype.val).det ≤ (1+M).det := by
  let p := (1 + (X : ℂ[X]) • M.map C).det
  have e : p.eval 1 = (1+M).det := by
    simp [p,eval_det]
  rw [← e,eval_eq_sum_range' (show p.natDegree < p.natDegree + I.card + 1 by omega)]
  simp only [p,coeff_det_one_add_X_smul_eq_sum_minors,one_pow,mul_one]
  refine le_trans ?_ (single_le_sum (fun k _ => sum_nonneg fun (s : Finset m) _ => (h.submatrix (Subtype.val : s → m)).det_nonneg)
    (mem_range.mpr (show I.card < p.natDegree + I.card + 1 by omega)))
  exact single_le_sum (fun (s : Finset m) _ => (h.submatrix (Subtype.val : s → m)).det_nonneg)
    (mem_powersetCard.mpr ⟨subset_univ I,rfl⟩)

variable {N D j : ℕ}

def weight (s : Fin N → ℝ) (A : Board N) := ∑ i ∈ A, s i

def scaling (D : ℕ) (s : Fin N → ℝ) : LayerOp N D :=
  diagonal fun A => (Real.exp (weight s A.val / 2) : ℂ)

theorem scalingStar (s : Fin N → ℝ) : (scaling D s)ᴴ = scaling D s := by
  rw [scaling, diagonal_conjTranspose]
  congr 1
  funext a
  rw [Pi.star_apply,Complex.star_def,Complex.conj_ofReal]

theorem scalingSquare (s : Fin N → ℝ) : scaling D s * scaling D s =
    diagonal (fun A => (Real.exp (weight s A.val) : ℂ)) := by
  rw [scaling,diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]

theorem degreeSum (s : Fin N → ℝ) (I : Finset (Slice N D)) :
    dot (degVec I) s = ∑ a : I, weight s a.val.val := by
  unfold dot degVec weight
  simp only [Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm, ← sum_attach]
  apply sum_congr rfl
  intro a _
  rw [← sum_filter, show univ.filter (fun i => i ∈ a.val.val) = a.val.val by ext; simp]

namespace RowBasis

variable (E : RowBasis N D)

def mat : Matrix (Fin E.rows) (Slice N D) ℂ := .of E.entry
def scaled (s : Fin N → ℝ) := E.mat * scaling D s
def gram (s : Fin N → ℝ) := 1 + E.scaled s * (E.scaled s)ᴴ
def design (s : Fin N → ℝ) := (E.scaled s)ᴴ * (E.gram s)⁻¹ * E.scaled s
def minor (I : Finset (Slice N D)) :=
  ((E.matᴴ * E.mat).submatrix (Subtype.val : I → Slice N D) Subtype.val).det
def potential (p s : Fin N → ℝ) := (E.gram s).det.re * Real.exp (-dot p s)

theorem gramPos (s : Fin N → ℝ) : (E.gram s).PosDef :=
  PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose _)

theorem minorPos {I : Finset (Slice N D)} (hI : independentCols E I) : 0 < E.minor I := by
  let B := E.mat.submatrix id (Subtype.val : I → Slice N D)
  have h : Function.Injective B.mulVec := Matrix.mulVec_injective_iff.mpr hI
  have he : E.minor I = (Bᴴ * B).det := by
    unfold minor B
    rw [conjTranspose_submatrix, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  rw [he]
  apply PosDef.det_pos
  refine posDef_iff_posSemidef_and_mulVec_injective.mpr
    ⟨posSemidef_conjTranspose_mul_self _,fun x y e => ?_⟩
  apply h
  rw [← sub_eq_zero, ← mulVec_sub, ← conjTranspose_mul_self_mulVec_eq_zero, mulVec_sub, e,sub_self]

theorem scaledMinor (s : Fin N → ℝ) (I : Finset (Slice N D)) :
    (((E.scaled s)ᴴ * E.scaled s).submatrix (Subtype.val : I → Slice N D) Subtype.val).det =
      E.minor I * (Real.exp (dot (degVec I) s) : ℂ) := by
  let f (A : I) : ℂ := Real.exp (weight s A.val.val/2)
  have he : ((E.scaled s)ᴴ * E.scaled s).submatrix (Subtype.val : I → Slice N D) Subtype.val =
      diagonal f * (E.matᴴ*E.mat).submatrix Subtype.val Subtype.val * diagonal f := by
    rw [scaled,conjTranspose_mul,scalingStar,← Matrix.mul_assoc, Matrix.mul_assoc (scaling D s)]
    ext a b
    simp only [scaling,submatrix_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,f]
  rw [he,det_mul,det_mul,det_diagonal,degreeSum, Real.exp_sum,Complex.ofReal_prod]
  unfold minor
  rw [mul_comm (∏ i, f i),mul_assoc,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  unfold f
  rw [← Complex.ofReal_mul,← Real.exp_add,add_halves]

theorem lower (s p : Fin N → ℝ) (I : Finset (Slice N D)) :
    (E.minor I).re * Real.exp (dot (degVec I) s - dot p s) ≤ E.potential p s := by
  have e := minorBound (posSemidef_conjTranspose_mul_self (E.scaled s)) I
  rw [scaledMinor,det_one_add_mul_comm] at e
  rw [sub_eq_add_neg,Real.exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  simpa only [gram,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero]
    using (Complex.le_def.mp e).1

end RowBasis
end Perm86.P1
