module

public import PermExit1P1.FourthMass

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N D j : ℕ} {P : LayerOp N j} {l c : ℝ}

namespace SpectralData
variable (S : SpectralData N D j c)

def inputSquare := (1-S.inputT)^2

def highCost (l : ℝ) :=
  schatten (2*l) S.exchangeTermᴴ * schatten (2*l) (cubic S.inputT - 1) +
  schatten (2*l) S.inputSquareᴴ * schatten (2*l) S.inputSquare

theorem highTrace (hp : Projector P) (hl : 1 ≤ l) :
    ‖normalized (P*S.higherTerms)‖ ≤ densityOf P.mulVecLin.range^(1-1/l) * S.highCost l := by
  have hj := S.room
  have hb (X Y : LayerOp N j) :
      ‖normalized (P*(X*Y))‖ ≤ densityOf P.mulVecLin.range^(1-1/l) *
        (schatten (2*l) Xᴴ * schatten (2*l) Y) := by
    simpa only [conjTranspose_conjTranspose] using pairHolder hp (by omega) hl Xᴴ Y
  have he : (1-S.inputT)^4 = S.inputSquare*S.inputSquare := by
    rw [inputSquare,← pow_add]
  rw [higherTerms,he,Matrix.mul_sub,highCost,mul_add,normalized,trace_sub,sub_div]
  exact (norm_sub_le ..).trans (add_le_add (hb ..) (hb ..))

def remainder (p : ℝ) (G : Fin N → Signs N → ℂ) (a : ℂ) :=
  S.exchangeTerm - exchangeMatrix j p G - a • (1 : LayerOp N j)

def remainderCost (p l : ℝ) (G : Fin N → Signs N → ℂ) (a : ℂ) :=
  schatten (2*l) (S.remainder p G a) + S.highCost l

theorem splitRemainder (hp : Projector P) (hl : 1 ≤ l)
    (p : ℝ) (G : Fin N → Signs N → ℂ) (a : ℂ) :
    ‖normalized (P*(S.exchangeTerm + S.higherTerms))‖ ≤
      ‖normalized (P * exchangeMatrix j p G)‖ + ‖a‖ * densityOf P.mulVecLin.range +
      densityOf P.mulVecLin.range^(1-1/l) * S.remainderCost p l G a := by
  have hj := S.room
  have h1 : ‖normalized (P*(a • (1 : LayerOp N j)))‖ = ‖a‖*densityOf P.mulVecLin.range := by
    rw [Matrix.mul_smul,Matrix.mul_one,normalized,trace_smul,projectionTrace hp.2,
      smul_eq_mul,mul_div_assoc,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
    rfl
  have e : S.exchangeTerm + S.higherTerms =
      (exchangeMatrix j p G + a • (1 : LayerOp N j)) +
      (S.remainder p G a + S.higherTerms) := by unfold remainder; abel
  rw [e,remainderCost, mul_add (densityOf P.mulVecLin.range^(1-1/l)),← h1]
  have step (X Y : LayerOp N j) :
      ‖normalized (P*(X+Y))‖ ≤ ‖normalized (P*X)‖ + ‖normalized (P*Y)‖ := by
    rw [Matrix.mul_add,normalized,normalized,normalized,trace_add,add_div]
    exact norm_add_le _ _
  exact (step ..).trans (add_le_add (step ..) ((step ..).trans (add_le_add
    (oneHolder hp (by omega) hl _) (S.highTrace hp hl))))

end SpectralData

end Perm86.P1
