module

public import PermExit1P1.ProjectionOp

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N D j : ℕ} {c : ℝ}

namespace SpectralData
variable (S : SpectralData N D j c)

def inputT := onLayer j S.T
def inputU := onLayer j S.U
def exchangeTerm := S.inputU - S.inputT
def higherTerms := S.exchangeTerm * (cubic S.inputT - 1) - (1-S.inputT)^4

theorem reduceResidual :
    S.residual - (S.exchangeTerm + S.higherTerms) =
      onLayer j (S.fullPull (cubic S.T) - S.U * cubic S.T) := by
  rw [S.restrictCubic]
  have he : S.inputT * cubic S.inputT = 1-(1-S.inputT)^4 := by
    unfold cubic
    noncomm_ring
  change S.pull (cubic S.output) - 1 - _ = _ - S.inputU * cubic S.inputT
  rw [higherTerms,Matrix.mul_sub,Matrix.mul_one,exchangeTerm,
    Matrix.sub_mul,he]
  abel

theorem projectionReduction (P : LayerOp N j) (ph : Pᴴ = P) (pp : P*P = P)
    (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) :
    |S.projectedLoss P - (normalized (P*(S.exchangeTerm + S.higherTerms))).re| ≤
      commutatorCost D c / N * densityOf P.mulVecLin.range := by
  have hh := orderedCommutator S lo hi
  have h1 := hh.1
  have h := projectedOperator P _ ph pp
    (div_nonneg h1.le (Nat.cast_nonneg N)) (restrictedAction _ hh.2.2.2)
  rw [← S.reduceResidual,Matrix.mul_sub,normalized,trace_sub,sub_div,Complex.sub_re] at h
  exact h

end SpectralData

end Perm86.P1
