module

public import PermExit1P1.Restrict

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N D j : ℕ} {c : ℝ}

namespace SpectralData
variable (S : SpectralData N D j c)

theorem layerPull (R : Op N) : onLayer j (S.fullPull R) = S.pull (onLayer (j+D) R) := by
  have hv (ν : Fin S.count) :
      (liftLayer N j)ᴴ * (S.A ν)ᴴ = (S.B ν)ᴴ * (liftLayer N (j+D))ᴴ := by
    rw [← conjTranspose_mul,S.liftA,conjTranspose_mul]
  rw [restrictLayer,fullPull,pull,restrictLayer]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  congr 1
  refine sum_congr rfl fun ν _ => ?_
  simp only [Matrix.mul_assoc,S.liftA]
  rw [← Matrix.mul_assoc,hv]
  simp only [Matrix.mul_assoc]

theorem restrictCubic :
    onLayer j (S.fullPull (cubic S.T) - S.U * cubic S.T) =
      S.pull (cubic S.output) - onLayer j S.U * cubic (onLayer j S.T) := by
  have e (q) : onLayer q (cubic S.T) = cubic (onLayer q S.T) := by
    rw [restrictLayer,Matrix.mul_assoc,intertwineCubic (S.liftT q),← Matrix.mul_assoc,
      liftIsometry,Matrix.one_mul]
  have h : onLayer j (S.fullPull (cubic S.T) - S.U*cubic S.T) =
      onLayer j (S.fullPull (cubic S.T)) - onLayer j (S.U*cubic S.T) := rfl
  rw [h,S.layerPull,e,show onLayer (j+D) S.T = S.output from S.compression.symm,
    restrictLayer j (S.U*_ ),Matrix.mul_assoc,Matrix.mul_assoc,
    intertwineCubic (S.liftT j),restrictLayer j S.U]
  simp only [Matrix.mul_assoc]

end SpectralData

end Perm86.P1
