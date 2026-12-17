module

public import PermExit1P1.Frame

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


variable {m α : Type} [Fintype m] [DecidableEq m] [Fintype α]
  (M : α → Matrix m m ℂ) (f : α → ℂ)

theorem kadison (h : ∀ a, (M a).PosSemidef) (hm : ∑ a, M a = 1) :
    (representation M f)ᴴ * representation M f ≤
      ∑ a, ((‖f a‖^2:ℝ):ℂ) • M a := by
  let A := representation M f
  have he (a) :
      (f a • (1 : Matrix m m ℂ) - A)ᴴ * M a * (f a • (1 : Matrix m m ℂ) - A) =
        ((‖f a‖^2:ℝ):ℂ) • M a - (star (f a) • M a)*A -
        Aᴴ*(f a • M a) + Aᴴ*M a*A := by
    rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_one,sub_mul,smul_mul,one_mul,
      mul_sub,Matrix.mul_smul,mul_one,smul_sub,smul_smul,sub_mul, Matrix.mul_smul,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,← Complex.star_def]
    abel
  have hh := posSemidef_sum univ (fun a _ =>
    (h a).conjTranspose_mul_mul_same (f a • (1 : Matrix m m ℂ) - A))
  have adj : ∑ a, star (f a) • M a = Aᴴ := by
    unfold A representation
    simp only [conjTranspose_sum,conjTranspose_smul, (fun a => (h a).1.eq)]
  simp only [he,sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    adj,hm,mul_one] at hh
  change (_ - Aᴴ*A - Aᴴ*A + Aᴴ*A).PosSemidef at hh
  rw [sub_add_cancel] at hh
  exact hh

def sqEig (A : Matrix m m ℂ) := (posSemidef_conjTranspose_mul_self A).1.eigenvalues

def schatten (l : ℝ) (A : Matrix m m ℂ) :=
  ((∑ i, (sqEig A i)^(l/2))/(Fintype.card m:ℝ))^(1/l)

theorem jensenTrace (h : ∀ a, (M a).PosSemidef) (hm : ∑ a, M a = 1)
    {l : ℝ} (hl : 2 ≤ l) :
    ∑ i, (sqEig (representation M f) i)^(l/2) ≤ ∑ a, (M a).trace.re * ‖f a‖^l := by
  let A := representation M f
  let hA := posSemidef_conjTranspose_mul_self A
  let U := hA.1.eigenvectorUnitary
  let B (a) := U.valᴴ * M a * U.val
  let w (i) (a) := (B a i i).re
  have hw (i a) : 0 ≤ w i a :=
    (Complex.nonneg_iff.mp ((h a).conjTranspose_mul_mul_same U.val).diag_nonneg).1
  have unit : U.valᴴ * U.val = 1 := U.property.1
  have unit' : U.val * U.valᴴ = 1 := U.property.2
  have hr (g : α → ℂ) : (∑ a, g a).re = ∑ a, (g a).re := by
    exact map_sum Complex.reCLM g _
  have hn (i) : ∑ a, w i a = 1 := by
    have e : ∑ a, B a = 1 := by
      unfold B
      rw [← Finset.sum_mul,← Finset.mul_sum,hm,mul_one,unit]
    unfold w
    rw [← hr,← Matrix.sum_apply,e,Matrix.one_apply_eq,Complex.one_re]
  have htr (a) : ∑ i, w i a = (M a).trace.re := by
    have e : (B a).trace = (M a).trace := by
      unfold B
      rw [trace_mul_cycle,unit',one_mul]
    rw [← e, Matrix.trace]
    exact (map_sum Complex.reCLM (fun i => B a i i) _).symm
  have hle (i) : sqEig A i ≤ ∑ a, w i a * ‖f a‖^2 := by
    have he := hA.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    have hj := (Matrix.le_iff.mp (kadison M f h hm)).conjTranspose_mul_mul_same U.val
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.star_eq_conjTranspose,he] at hj
    have hi := hj.diag_nonneg (i := i)
    rw [Matrix.sub_apply,sub_nonneg,diagonal_apply_eq] at hi
    have ht := (Complex.le_def.mp hi).1
    simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hr,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,mul_comm (‖_‖^2)] at ht
    exact ht
  simp_rw [← htr,Finset.sum_mul]
  rw [sum_comm (s := (univ : Finset α))]
  refine sum_le_sum fun i _ => ?_
  refine (Real.rpow_le_rpow (hA.eigenvalues_nonneg i) (hle i) (show 0 ≤ l/2 by linarith)).trans ?_
  have hj := (convexOn_rpow (show 1 ≤ l/2 by linarith)).map_sum_le
    (fun a _ => hw i a) (hn i) (p := fun a => ‖f a‖^2) (fun a _ => sq_nonneg _)
  simp only [smul_eq_mul,← Real.rpow_natCast_mul (norm_nonneg _), Nat.cast_ofNat,
    mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at hj
  exact hj

end Perm86.P1
