module

public import PermExit1P1.Incidence

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.NoncommRing

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder
noncomputable section
namespace Perm86.P1


abbrev Board (N : ℕ) := Finset (Fin N)
abbrev Op (N : ℕ) := Matrix (Board N) (Board N) ℂ

def stars {N D : ℕ} (Q : Matrix (Slice N D) (Slice N D) ℂ) (i : Fin N) :=
  ∑ A : Slice N D, if i ∈ A.val then Q A A else 0

structure SpectralData (N D j : ℕ) (c : ℝ) where
  degree : 1 ≤ D ∧ D ≤ N
  room : j+D ≤ N
  positive : 0 < c
  count : ℕ
  u : Matrix (Slice N D) (Fin count) ℂ
  contraction : (1 - u*uᴴ).PosSemidef
  equalStars : ∀ i i', stars (u*uᴴ) i = stars (u*uᴴ) i'
  density : c*(N:ℝ)^D ≤ (u*uᴴ).trace.re

variable {N D j q : ℕ} {c : ℝ}

def raiseSet (A : Board N) : Op N :=
  .of fun S R => if A ⊆ S ∧ S \ A = R then 1 else 0

namespace SpectralData

variable (S : SpectralData N D j c)

def Q := S.u*S.uᴴ
def total := S.Q.trace.re
def plus := S.total * (Nat.choose (j+D) D : ℝ) / N.choose D
def minus := S.total * (Nat.choose (N-j) D : ℝ) / N.choose D
def A (ν : Fin S.count) : Op N := ∑ a : Slice N D, S.u a ν • raiseSet a.val
def T : Op N := (S.plus : ℂ)⁻¹ • ∑ ν, S.A ν * (S.A ν)ᴴ
def U : Op N := (S.minus : ℂ)⁻¹ • ∑ ν, (S.A ν)ᴴ * S.A ν

theorem Qpos : S.Q.PosSemidef := posSemidef_self_mul_conjTranspose _
theorem trQ : S.Q.trace = (S.total : ℂ) := by
  have h := S.Qpos.trace_nonneg
  exact Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp h).2.symm)

theorem positiveConstants : 0 < S.total ∧ 0 < S.plus ∧ 0 < S.minus := by
  have hd := S.degree
  have hj := S.room
  have hn : 0 < N := by omega
  have hc := S.positive
  have h : 0 < S.total := lt_of_lt_of_le (by positivity) S.density
  have a := Nat.choose_pos hd.2
  have b := Nat.choose_pos (show D ≤ j+D by omega)
  have d := Nat.choose_pos (show D ≤ N-j by omega)
  unfold plus minus
  exact ⟨h, by positivity, by positivity⟩

theorem balance :
    S.minus * N.choose j = S.plus * N.choose (j+D) := by
  have h := Nat.choose_mul (n := N) (show j ≤ j+D by omega)
  rw [Nat.add_sub_cancel_left, ← Nat.choose_symm (show j ≤ j+D by omega),
    Nat.add_sub_cancel_left] at h
  have e : (N.choose (j+D):ℝ) * (j+D).choose D = N.choose j * ((N-j).choose D:ℝ) := by
    exact_mod_cast h
  unfold plus minus
  linear_combination -S.total/(N.choose D:ℝ) * e

theorem expandT :
    S.T = (S.plus:ℂ)⁻¹ • ∑ a : Slice N D, ∑ b : Slice N D,
      S.Q a b • (raiseSet a.val * (raiseSet b.val)ᴴ) := by
  unfold T A
  simp only [conjTranspose_sum, conjTranspose_smul, Finset.sum_mul, Finset.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [sum_comm]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Q, Matrix.mul_apply, Finset.sum_smul]
  simp [conjTranspose_apply, mul_comm]

theorem expandU :
    S.U = (S.minus:ℂ)⁻¹ • ∑ a : Slice N D, ∑ b : Slice N D,
      S.Q a b • ((raiseSet b.val)ᴴ * raiseSet a.val) := by
  unfold U A
  simp only [conjTranspose_sum, conjTranspose_smul, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Q, Matrix.mul_apply, Finset.sum_smul]
  simp [conjTranspose_apply]

end SpectralData

theorem raisingAlt (a X Y : Board N) :
    raiseSet a X Y = if Disjoint a Y ∧ a ∪ Y = X then 1 else 0 := by
  simp only [raiseSet,of_apply]
  have e : a ⊆ X ∧ X \ a = Y ↔ Disjoint a Y ∧ a ∪ Y = X := by
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi, union_sdiff_of_subset h⟩
    · rintro ⟨h,rfl⟩
      exact ⟨subset_union_left, union_sdiff_cancel_left h⟩
  simp only [e]

theorem forwardEntry (a b X Y : Board N) :
    (raiseSet a * (raiseSet b)ᴴ) X Y =
    if a ⊆ X ∧ b ⊆ Y ∧ X \ a = Y \ b then 1 else 0 := by
  rw [Matrix.mul_apply, sum_eq_single (X \ a)]
  · simp only [raiseSet,of_apply,conjTranspose_apply]
    split_ifs <;> simp_all
  · intro Z _ h
    simp [raiseSet,Ne.symm h]
  · simp

theorem backwardEntry (a b X Y : Board N) :
    ((raiseSet b)ᴴ * raiseSet a) X Y =
    if Disjoint b X ∧ Disjoint a Y ∧ b ∪ X = a ∪ Y then 1 else 0 := by
  rw [Matrix.mul_apply, sum_eq_single (b ∪ X)]
  · simp only [conjTranspose_apply,raisingAlt]
    split_ifs <;> simp_all
  · intro Z _ h
    simp [conjTranspose_apply,raisingAlt,Ne.symm h]
  · simp

end Perm86.P1
