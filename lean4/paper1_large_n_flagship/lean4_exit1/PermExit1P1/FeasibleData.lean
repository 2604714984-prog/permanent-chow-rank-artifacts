module
public import PermExit1P1.Interface

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j : ℕ} {c : ℝ}

theorem identityStars (hd : D ≤ N) (i : Fin N) :
    stars (1 : LayerOp N D) i = ((N-1).choose (N-D):ℂ) := by
  simpa [stars,Complex.ofReal_sum] using congrArg Complex.ofReal (overCount {i} D hd)

theorem dataFeasible (hd : 1 ≤ D) (hj : j+D ≤ N) (hc : 0 < c) :
    Nonempty (SpectralData N D j c) ↔ c*(N:ℝ)^D ≤ N.choose D := by
  have he : (1 : LayerOp N D).trace.re = (N.choose D:ℝ) := by
    rw [trace_one,sliceCard,← Complex.ofReal_natCast,Complex.ofReal_re]
  constructor
  · rintro ⟨S⟩
    have h := (Complex.nonneg_iff.mp S.contraction.trace_nonneg).1
    rw [trace_sub,Complex.sub_re,he,sub_nonneg] at h
    exact S.density.trans h
  intro ht
  have hD : D ≤ N := by omega
  obtain ⟨S,_⟩ := spectralInput ⟨hd,hD⟩ hj hc 1 PosSemidef.one le_rfl
    (fun i k => (identityStars hD i).trans (identityStars hD k).symm) (he.symm ▸ ht)
  exact ⟨S⟩

theorem middleDensity (h : 2*D ≤ N) :
    (1 / (2^D*(D.factorial:ℝ))) * (N:ℝ)^D ≤ N.choose D := by
  have hm : N ≤ 2*(N+1-D) := by omega
  have hh := (Nat.pow_le_pow_left hm D)
  rw [mul_pow] at hh
  have ht := hh.trans (Nat.mul_le_mul_left _ (N.pow_sub_le_descFactorial D))
  rw [Nat.descFactorial_eq_factorial_mul_choose] at ht
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by have := Nat.factorial_pos D;positivity),
    mul_comm (N.choose D:ℝ),mul_assoc]
  exact_mod_cast ht

end Perm86.P1
