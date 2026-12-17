module

public import PermExit1P1.Mixing

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


variable {N D j : ℕ} {c : ℝ}

def squareMass (A : LayerOp N j) : ℝ := ∑ a, ∑ b, ‖A a b‖^2

theorem squareTrace (A : LayerOp N j) : (Aᴴ*A).trace = (squareMass A:ℂ) := by
  rw [squareMass,sum_comm,Complex.ofReal_sum,Matrix.trace]
  refine sum_congr rfl fun a _ => ?_
  rw [diag_apply,Matrix.mul_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [conjTranspose_apply,mul_comm,Complex.star_def,Complex.mul_conj,Complex.sq_norm]

theorem projectionCauchy (P A : LayerOp N j) (ph : Pᴴ = P) (pp : P*P = P) :
    (P*A).trace.re^2 ≤ P.rank * squareMass A := by
  have pos (t : ℝ) : 0 ≤ (P.rank:ℝ)*t^2 - 2*t*(P*A).trace.re + squareMass A := by
    have h := (posSemidef_conjTranspose_mul_self ((t:ℂ) • P - A)).trace_nonneg
    rw [conjTranspose_sub,conjTranspose_smul,ph,Complex.star_def,Complex.conj_ofReal,
      sub_mul,mul_sub,mul_sub,Matrix.smul_mul, Matrix.mul_smul,Matrix.smul_mul, Matrix.mul_smul,
      pp,trace_sub,trace_sub,trace_sub,trace_smul,trace_smul,trace_smul,trace_smul,
      squareTrace,projectionTrace pp,trace_mul_comm Aᴴ P,← ph,← conjTranspose_mul,
      trace_conjTranspose,ph] at h
    have he := (Complex.nonneg_iff.mp h).1
    simp [Complex.mul_re] at he
    rw [trace_mul_comm A P] at he
    linarith
  rcases P.rank.eq_zero_or_pos with he|he
  · have hpos := posSemidef_conjTranspose_mul_self P
    rw [ph,pp] at hpos
    have h := hpos.trace_eq_zero_iff.mp (by rw [projectionTrace pp,he,Nat.cast_zero])
    simp [h]
  have hn : (0:ℝ) < P.rank := by positivity
  have h := pos ((P*A).trace.re / P.rank)
  field_simp at h
  linarith

namespace SpectralData
variable (S : SpectralData N D j c)

def residual := S.pull (cubic S.output) - 1
def fullLoss := squareMass ((1-S.output)^2) / (N.choose (j+D):ℝ)
def projectedLoss (P : LayerOp N j) := (normalized (P*S.residual)).re

theorem fullTraceLoss : normalized S.residual = -(S.fullLoss:ℂ) := by
  rw [residual,fourthTrace,fullLoss,Complex.ofReal_div,Complex.ofReal_natCast,
    ← squareTrace,conjTranspose_pow,conjTranspose_sub,conjTranspose_one,S.outputPos.1.eq,
    ← pow_add,normalized]

theorem projectedBound (P : LayerOp N j) (ph : Pᴴ = P) (pp : P*P = P) :
    |S.projectedLoss P| ≤ Real.sqrt (densityOf P.mulVecLin.range *
      (squareMass S.residual / N.choose j)) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,projectedLoss,normalized,← Complex.ofReal_natCast,Complex.div_ofReal_re,
    div_pow,densityOf,div_mul_div_comm,pow_two (N.choose j:ℝ)]
  exact div_le_div_of_nonneg_right (projectionCauchy P S.residual ph pp) (by positivity)

theorem projectedSum (P : LayerOp N j) :
    S.projectedLoss P + S.projectedLoss (1-P) = -S.fullLoss := by
  rw [projectedLoss,projectedLoss,← Complex.add_re]
  have he : normalized (P*S.residual) + normalized ((1-P)*S.residual) =
      normalized S.residual := by
    rw [normalized,normalized,← add_div,← trace_add,← add_mul,add_sub_cancel,one_mul]
    rfl
  rw [he,fullTraceLoss,Complex.neg_re,Complex.ofReal_re]

theorem densityBounds {W : Space N D} (hw : S.Q.mulVecLin.range ≤ W)
    (P : LayerOp N j) (ph : Pᴴ = P) (pp : P*P = P) :
    let V := P.mulVecLin.range
    densityOf V - min |S.projectedLoss P| (|S.projectedLoss (1-P)|+S.fullLoss)
      ≤ densityOf (productSpace W V) ∧
    meanMix (1-P) = meanMix P ∧ densityOf (1-P).mulVecLin.range = 1 - densityOf V := by
  intro V
  have hb := (part1_2 S W V hw P ph pp rfl).2.2.2.2.2.2.1
  have hN := S.room
  have hp : (0:ℝ) < N.choose j := by exact_mod_cast Nat.choose_pos (show j ≤ N by omega)
  have he : S.projectedLoss P = (normalized (P*S.pull (cubic S.output))).re -
      densityOf V := by
    rw [projectedLoss,residual,Matrix.mul_sub,Matrix.mul_one,normalized,trace_sub,
      projectionTrace pp,sub_div,Complex.sub_re,← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]
    rfl
  refine ⟨?_, meanMixComplement pp ph,?_⟩
  · have h := S.projectedSum P
    rcases le_total |S.projectedLoss P| (|S.projectedLoss (1-P)|+S.fullLoss) with h1|h1
    · rw [min_eq_left h1]
      linarith [neg_le_abs (S.projectedLoss P)]
    rw [min_eq_right h1]
    linarith [le_abs_self (S.projectedLoss (1-P))]
  · have h : (P.rank:ℝ) + (1-P).rank = (N.choose j:ℝ) := by exact_mod_cast rankSplit pp
    change ((1-P).rank:ℝ)/N.choose j = 1 - (P.rank:ℝ)/N.choose j
    field_simp
    linarith

end SpectralData
end Perm86.P1
