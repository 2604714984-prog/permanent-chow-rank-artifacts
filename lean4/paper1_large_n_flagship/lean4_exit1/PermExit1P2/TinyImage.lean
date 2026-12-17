module

public import PermExit1P2.TinyChain
public import PermExit1P2.TinyLayer

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] [CharZero K] {n s j : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n} {A : LocalInput I L n2} {B : StrictMax A}

namespace Tiny

theorem growth (t : TinyScale n) (h : AlgebraLaws A) (B : StrictMax A)
    (l : A.image (I.phi L (smallSpan n)) = I.phi L (smallSpan n+2)) :
    density (powerPiece A B (smallSpan n+2)) ≤
      (1+t.constants.ratio/√n)*density (powerPiece A B (smallSpan n)) := by
  have up := (t.layers A.s A.valid.2).1
  have c := Nat.choose_pos (show A.s+smallSpan n ≤ n by omega)
  have d := Nat.choose_pos up
  have k := B.Y.iterate (smallSpan n) (I.phi L (smallSpan n))
  rw [← pieces h B,image h B l] at k
  have e := (t.ratio.2 A.s A.valid.2)
  apply le_trans _ (mul_le_mul_of_nonneg_right e (by unfold density dim;positivity))
  unfold density
  rw [show layerRatio n (A.s+smallSpan n) 2 =
    (n.choose (A.s+smallSpan n+2):ℝ)/n.choose (A.s+smallSpan n) from rfl]
  apply le_trans (div_le_div_of_nonneg_right k (by positivity))
  apply le_of_eq
  simp only [← Nat.add_assoc]
  field_simp

theorem finalStep (t : TinyScale n) (h : AlgebraLaws A) (laws : P2SliceInterface A)
    (B : StrictMax A) (w : totalMean L ∅ ⌊sam*n⌋₊ ≤ loss A)
    (l : A.image (I.phi L (smallSpan n)) = I.phi L (smallSpan n+2)) :
    density (powerPiece A B (smallSpan n+1))-density (powerPiece A B (smallSpan n)) ≤
    t.constants.ratio/√n*density (powerPiece A B (smallSpan n))+loss A := by
  linarith only [growth t h B l,densityStep t laws B w (smallSpan n+1) le_rfl]

theorem sizeBound (w : prefixRoom n 3 sam) : 32 ≤ sam*n := by
  have q := prefixSmall w
  norm_num at q
  have y : 0 ≤ power n 3 4 := by unfold power;positivity
  have z : 0 ≤ power n 19 20 := by unfold power;positivity
  linarith

theorem rate : 0 < sam ∧ sam < 1/100 := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 7 ≤ 16001 by decide)
  have a := inv_anti₀ (by norm_num : (0:ℝ) < 2^7) h
  unfold sam
  rw [zpow_neg,zpow_ofNat]
  exact ⟨by positivity,a.trans_lt (by norm_num)⟩

def factor := 6528/sam
def entropyRate := 1/(2*(2*factor+1))

theorem entropyPositive : 0 < entropyRate ∧ entropyRate ≤ 1 := by
  have h : 0 < factor := div_pos (by norm_num) rate.1
  unfold entropyRate
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

