module

public import PermExit1P1.Compress

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N j : ℕ} {C : ℝ}

theorem restrictedAction (M : Op N) (h : ∀ x, √(energy (M *ᵥ x)) ≤ C * √(energy x))
    (z : Slice N j → ℂ) :
    √(energy (onLayer j M *ᵥ z)) ≤ C * √(energy z) := by
  rw [restrictLayer,← mulVec_mulVec,← mulVec_mulVec,liftLayer,coordinatePull]
  have hh := h (coordinate (layerIndex N j) *ᵥ z)
  rw [pushEnergy] at hh
  exact (sqrt_le_sqrt (pullEnergy ..)).trans hh

theorem columnEnergy (A : LayerOp N j) :
    squareMass A = ∑ i, energy (A.col i) := by
  unfold squareMass energy
  rw [sum_comm];rfl

theorem projectedOperator (P A : LayerOp N j) (ph : Pᴴ = P) (pp : P*P = P)
    (hc : 0 ≤ C) (ha : ∀ z, √(energy (A *ᵥ z)) ≤ C * √(energy z)) :
    |(normalized (P*A)).re| ≤ C * densityOf P.mulVecLin.range := by
  have hp : squareMass P = (P.rank:ℝ) := by
    have he := squareTrace P
    rw [ph,pp,projectionTrace pp] at he
    exact_mod_cast he.symm
  have he : squareMass (A*P) ≤ C^2 * P.rank := by
    rw [← hp,columnEnergy,columnEnergy,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have he := pow_le_pow_left₀ (sqrt_nonneg _) (ha (P.col i)) 2
    rw [sq_sqrt (energyNonneg _),mul_pow,sq_sqrt (energyNonneg _)] at he
    exact he
  have ht := projectionCauchy P (A*P) ph pp
  rw [← Matrix.mul_assoc,trace_mul_cycle,pp] at ht
  have hb : |(P*A).trace.re| ≤ C * P.rank := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact ht.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans (le_of_eq (by ring)))
  have hnorm : |(N.choose j:ℝ)| = (N.choose j:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [normalized,← Complex.ofReal_natCast,Complex.div_ofReal_re,abs_div,
      hnorm,densityOf,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb (by positivity)

end Perm86.P1
