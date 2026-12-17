module

public import PermExit1P1.ForwardStack
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N D j m : ℕ} {c : ℝ}

def normCost (D : ℕ) (c : ℝ) := (3:ℝ)^D * D.factorial / c

theorem normCostPos (D : ℕ) (hc : 0 < c) : 0 < normCost D c := by
  have := Nat.factorial_pos D
  unfold normCost
  positivity

namespace SpectralData
variable (S : SpectralData N D j c)

theorem ratioControl (h : N ≤ 3*(m+1-D)) :
    (N.choose D:ℝ) ≤ normCost D c * (S.total * m.choose D / N.choose D) := by
  have hp : (0:ℝ) < N.choose D := by exact_mod_cast Nat.choose_pos S.degree.2
  have hc := S.positive
  have he : (N:ℝ)^D ≤ (3:ℝ)^D * D.factorial * m.choose D := by
    have h' := Nat.pow_le_pow_left h D
    rw [mul_pow] at h'
    have h1 := (m.pow_sub_le_descFactorial D)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
    rw [mul_assoc]
    exact_mod_cast h'.trans (Nat.mul_le_mul_left _ h1)
  have h1 : (N.choose D:ℝ) ≤ (N:ℝ)^D := by exact_mod_cast Nat.choose_le_pow N D
  have h2 := mul_le_mul (h1.trans he) (show c*(N:ℝ)^D ≤ S.total from S.density) (by positivity) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (N.choose D:ℝ)*c by positivity)
  unfold normCost
  field_simp
  nlinarith only [h2,h3]

theorem ratioBand (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) :
    (N.choose D:ℝ) ≤ normCost D c*S.plus ∧
    (N.choose D:ℝ) ≤ normCost D c*S.minus :=
  ⟨S.ratioControl (m := j+D) (by omega),S.ratioControl (m := N-j) (by omega)⟩

theorem forward : S.T = (S.plus:ℂ)⁻¹ • forwardBlock S.Qᵀ := by
  rw [S.expandT,forwardBlock,sum_comm]
  rfl

theorem siteBound (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (x : Board N → ℂ) :
    ∑ i, energy (comm S.T i *ᵥ x) ≤
      (normCost D c ^ 2 * siteCost D) * energy x / N := by
  have hp := S.positiveConstants.2.1
  have hd := S.degree
  have hn : 0 < N := by omega
  have he (i) : comm S.T i = (S.plus:ℂ)⁻¹ • comm (forwardBlock S.Qᵀ) i := by
    rw [S.forward,comm,comm,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
  simp only [he,smul_mulVec,energySmul,← Finset.mul_sum,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp]
  have h := forwardStack hd.2 hn _ S.coefficient.2.2.2 x
  have h1 := pow_le_pow_left₀ (by positivity) (S.ratioBand lo hi).1 2
  have h2 : 0 ≤ siteCost D := by unfold siteCost; positivity
  have hx := energyNonneg x
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  calc
    _ ≤ S.plus⁻¹^2 * (siteCost D * (normCost D c*S.plus)^2 * energy x/N) := by gcongr
    _ = _ := by field_simp

end SpectralData

end Perm86.P1
