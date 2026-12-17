module

public import PermExit1P2.TinyWindow
public import PermExit1P2.CommonLex

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] [CharZero K] {n s j : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n} {A : LocalInput I L n2} {B : StrictMax A}

namespace Tiny

end Tiny

open Tiny

/-- 棋盘度数、实际乘积、最大化空间和共同排列使用同一份输入。 -/
theorem tiny16 (B : StrictMax A) (t : TinyScale n)
    (b : Board A (smallSpan n)) (alg : AlgebraLaws A)
    (laws : ColumnLaws I L) (sl : P2SliceInterface A)
    (f : coefficients I (A.s+smallSpan n)) {x : ℝ} (sample : SampleScale n x)
    (w : prefixRoom n 3 sam) (price : t.constants.lex = entropyRate) :
    0 < density B.Y.Y ∧ A.B*(n:ℝ)^(-100:ℤ) ≤ 2*density B.Y.Y*(n:ℝ)^(-98:ℤ) ∧
    A.image (I.phi L (smallSpan n)) = I.phi L (smallSpan n+2) ∧
    log (1/density B.Y.Y) ≤ t.constants.logCap*√n*log n := by
  have h := b.full t.subboard.2.1 t.subboard.2.2
  obtain ⟨y,_,d⟩ := B.tinyStart
  refine ⟨y,d,h,?_⟩
  have r := physicalRank laws sl
  have z : 0 ≤ Tiny.loss A := mul_nonneg A.headNonneg (by positivity)
  have q : totalMean L ∅ ⌊sam*n⌋₊ ≤ Tiny.loss A := (fixedFromHeads sample laws B.small).1
  have u := densityLow t sl B q
  have k : 0 < density (powerPiece A B (smallSpan n)) := (half_pos y).trans_le u
  have g : Tiny.loss A ≤ 4*density (powerPiece A B (smallSpan n))*(n:ℝ)^(-98:ℤ) :=
    d.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  apply tinyLog t y k (densityUp t B le_rfl)
  rw [price]
  apply Tiny.entropyBound t w k z g (finalStep t alg sl B q h)
  have e := Tiny.room w (by exact_mod_cast (show 1 ≤ n by omega)) A.valid.2
  have a := commonLex15 (Tiny.neighbor sl r f) (productStep (B:=B) f) e z
    (by rw [← r.total];exact q)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,c⟩ := a
  exact c

