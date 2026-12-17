module

public import PermExit1P1.Operators

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


variable {m : Type} [Fintype m] [DecidableEq m] {T S : Matrix m m ℂ}

def cubic (T : Matrix m m ℂ) := 1 + (1-T) + (1-T)^2 + (1-T)^3

theorem fourthIdentity (T : Matrix m m ℂ) :
    cubic T * T = 1 - (1-T)^4 := by
  unfold cubic
  noncomm_ring

theorem rankTrace (h : S.PosSemidef) (hu : S ≤ 1) :
    S.trace ≤ (S.rank:ℂ) := by
  have he (i : m) : (h.1.eigenvalues i:ℂ) ≤ 1 := by
    have e := (Matrix.le_iff.mp hu).conjTranspose_mul_mul_same
      (h.1.eigenvectorUnitary.val)
    have t := h.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at t
    rw [Matrix.mul_sub,Matrix.sub_mul,mul_one,← Matrix.star_eq_conjTranspose,
      Unitary.coe_star_mul_self,t] at e
    have z := e.diag_nonneg (i := i)
    rw [Matrix.sub_apply,Matrix.one_apply_eq,diagonal_apply_eq] at z
    exact sub_nonneg.mp z
  rw [h.1.trace_eq_sum_eigenvalues,h.1.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  rw [← sum_boole]
  apply sum_le_sum
  intro i _
  by_cases hi : h.1.eigenvalues i = 0
  · simp [hi]
  · rw [ite_eq_left hi]
    exact he i

def invRoot (h : T.PosSemidef) : Matrix m m ℂ :=
  Unitary.conjStarAlgAut ℂ _ h.1.eigenvectorUnitary
    (diagonal fun i => (((Real.sqrt (h.1.eigenvalues i))⁻¹ : ℝ) : ℂ))

def supportInv (h : T.PosSemidef) := invRoot h * invRoot h
def kernelPart (h : T.PosSemidef) := 1 - T * supportInv h

theorem rootIdentities (h : T.PosSemidef) :
    (invRoot h)ᴴ = invRoot h ∧ T * invRoot h = invRoot h * T ∧
    T * invRoot h * invRoot h * T = T ∧ invRoot h * invRoot h * T * invRoot h = invRoot h := by
  let U := Unitary.conjStarAlgAut ℂ _ h.1.eigenvectorUnitary
  let w (i : m) : ℂ := ((Real.sqrt (h.1.eigenvalues i))⁻¹ : ℝ)
  let d (i : m) : ℂ := (h.1.eigenvalues i:ℂ)
  have e : T = U (diagonal d) := h.1.spectral_theorem
  have ew : invRoot h = U (diagonal w) := rfl
  have hw (i) : w i * w i * d i * w i = w i ∧ d i * w i * w i * d i = d i := by
    unfold w d
    have he := Real.sq_sqrt (h.eigenvalues_nonneg i)
    by_cases hi : Real.sqrt (h.1.eigenvalues i) = 0
    · rw [hi,zero_pow (by decide)] at he
      simp [← he]
    · have hz : (Real.sqrt (h.1.eigenvalues i):ℂ) ≠ 0 := by exact_mod_cast hi
      have ee : (Real.sqrt (h.1.eigenvalues i):ℂ)^2 = (h.1.eigenvalues i:ℂ) := by
        exact_mod_cast he
      rw [Complex.ofReal_inv]
      constructor <;> field_simp <;> rw [ee]; ring
  rw [ew]
  conv => enter [2]; rw [e]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← Matrix.star_eq_conjTranspose, ← map_star,Matrix.star_eq_conjTranspose,
      diagonal_conjTranspose]
    congr 2
    ext i
    simp [w]
  · rw [← map_mul,← map_mul,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp [mul_comm]
  · simp only [← map_mul,diagonal_mul_diagonal]
    exact congrArg (fun v => U (diagonal v)) (funext fun i => (hw i).2)
  · simp only [← map_mul,diagonal_mul_diagonal]
    exact congrArg (fun v => U (diagonal v)) (funext fun i => (hw i).1)


theorem kernelLaws (h : T.PosSemidef) :
    (kernelPart h).PosSemidef ∧ kernelPart h * T = 0 ∧
    T * kernelPart h = 0 ∧ kernelPart h * kernelPart h = kernelPart h ∧
    supportInv h * kernelPart h = 0 := by
  obtain ⟨hz,hc,ht,hr⟩ := rootIdentities h
  have hp : kernelPart h * T = 0 := by
    rw [kernelPart, sub_mul,one_mul,supportInv,← mul_assoc,ht,sub_self]
  have he : (kernelPart h)ᴴ = kernelPart h := by
    rw [kernelPart,supportInv,conjTranspose_sub,conjTranspose_one,conjTranspose_mul,
      conjTranspose_mul,hz,h.isHermitian.eq,mul_assoc,← hc,← mul_assoc,← hc,mul_assoc]
  have hi : kernelPart h * kernelPart h = kernelPart h := by
    conv_lhs => rhs; rw [kernelPart]
    rw [mul_sub,mul_one,← mul_assoc,hp, zero_mul,sub_zero]
  have hh := posSemidef_conjTranspose_mul_self (kernelPart h)
  rw [he,hi] at hh
  refine ⟨hh,hp,?_,hi,?_⟩
  · have e := congrArg Matrix.conjTranspose hp
    rwa [conjTranspose_mul,h.isHermitian.eq,he,conjTranspose_zero] at e
  · rw [kernelPart,mul_sub,mul_one,supportInv,← mul_assoc,← mul_assoc,hr,sub_self]

theorem traceKernel (h : T.PosSemidef) (hs : S.PosSemidef) (hu : S ≤ T) :
    (S * kernelPart h).trace = 0 := by
  obtain ⟨hp,hpt,_,hi,_⟩ := kernelLaws h
  have h1 := (hs.mul_mul_conjTranspose_same (kernelPart h)).trace_nonneg
  have h2 := ((Matrix.le_iff.mp hu).mul_mul_conjTranspose_same (kernelPart h)).trace_nonneg
  rw [hp.isHermitian.eq,trace_mul_cycle,hi] at h1
  rw [hp.isHermitian.eq,trace_mul_cycle,hi,mul_sub,hpt,zero_sub,trace_neg] at h2
  rw [trace_mul_comm]
  exact le_antisymm (neg_nonneg.mp h2) h1

theorem supportUpper (h : T.PosSemidef) (hs : S.PosSemidef) (hu : S ≤ T) :
    (S * supportInv h).trace ≤ (S.rank:ℂ) := by
  obtain ⟨hz,hc,_,_⟩ := rootIdentities h
  have h1 := hs.mul_mul_conjTranspose_same (invRoot h)
  have h2 := (Matrix.le_iff.mp hu).mul_mul_conjTranspose_same (invRoot h)
  rw [hz] at h1
  rw [hz,mul_sub,sub_mul,← hc,mul_assoc T] at h2
  have h3 := (kernelLaws h).1.add h2
  rw [kernelPart,supportInv,sub_add_sub_cancel] at h3
  have hr := rankTrace h1 (Matrix.le_iff.mpr h3)
  rw [supportInv,← mul_assoc,trace_mul_cycle]
  exact hr.trans (by exact_mod_cast ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))

theorem supportLower (h : T.PosSemidef) (hs : S.PosSemidef) (hu : S ≤ T) :
    (S * cubic T).trace ≤ (S * supportInv h).trace := by
  obtain ⟨hz,hc,_,_⟩ := rootIdentities h
  obtain ⟨hp,_,ht,_,_⟩ := kernelLaws h
  have e : cubic T * kernelPart h = kernelPart h + kernelPart h +
      kernelPart h + kernelPart h := by
    have hb : (1-T) * kernelPart h = kernelPart h := by rw [sub_mul,ht,one_mul,sub_zero]
    simp only [cubic,add_mul,one_mul,pow_succ,pow_zero]
    simp only [mul_assoc,hb]
  have hc' : Commute (supportInv h) ((1-T)^2) := by
    have hct : Commute (invRoot h) T := hc.symm
    exact ((Commute.one_right _).sub_right (hct.mul_left hct)).pow_right 2
  have eq : (1-T)^2 * invRoot h * ((1-T)^2 * invRoot h)ᴴ =
      supportInv h - cubic T + cubic T * kernelPart h := by
    rw [conjTranspose_mul,hz,conjTranspose_pow,conjTranspose_sub,conjTranspose_one,
      h.isHermitian.eq,mul_assoc,← mul_assoc (invRoot h), ← supportInv,
      hc'.eq,← mul_assoc,← pow_add,show 2+2 = 4 by rfl,
      ← sub_sub_cancel (1 : Matrix m m ℂ) ((1-T)^4),← fourthIdentity, kernelPart]
    noncomm_ring
  have hn := (hs.conjTranspose_mul_mul_same ((1-T)^2 * invRoot h)).trace_nonneg
  rw [trace_mul_cycle,eq,e,trace_mul_comm] at hn
  simp only [mul_add,mul_sub,trace_add,trace_sub,traceKernel h hs hu,add_zero] at hn
  exact sub_nonneg.mp hn

end Perm86.P1
