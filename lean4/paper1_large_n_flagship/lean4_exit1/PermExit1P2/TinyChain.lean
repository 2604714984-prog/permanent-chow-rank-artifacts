module

public import PermExit1P2.TinyAlgebra
public import PermExit1P2.TreeBound
public import PermExit1P2.ThreePlan

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] [CharZero K] {n s j : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n} {A : LocalInput I L n2} {B : StrictMax A}

namespace Tiny

def loss (A : LocalInput I L n2) := A.B*(n:ℝ)^(-100:ℤ)

theorem densityStep (t : TinyScale n) (laws : P2SliceInterface A) (B : StrictMax A)
    (w : totalMean L ∅ ⌊sam*n⌋₊ ≤ loss A) (j : ℕ) (hj : j ≤ smallSpan n+1) :
    density (powerPiece A B j) ≤ density (powerPiece A B (j+1))+loss A := by
  let k := A.s+j
  obtain ⟨u,d⟩ := t.layers A.s A.valid.2
  obtain ⟨q,r,_⟩ := d k (mem_Icc.mpr (by unfold k;omega))
  have l : ⌊sam*n⌋₊ ≤ n := by
    have h : sam ≤ 1 := by linarith [samHalfRange.2]
    have z : 0 < sam := by linarith [samHalfRange.1]
    exact_mod_cast ((Nat.floor_le (by positivity : 0 ≤ sam*n)).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) n) h))
  have b : defectMean L ∅ (adjacentSize n k)/(adjacentSize n k:ℝ) ≤ loss A := by
    have p : (1:ℝ) ≤ adjacentSize n k := by exact_mod_cast q
    rw [div_le_iff₀ (by linarith : 0 < (adjacentSize n k:ℝ))]
    have g := totalMono L (∅ : Flags n) q r (by simpa)
    exact ((sub_le_self _ (nullityNonneg L ∅)).trans (g.trans w)).trans
      (le_mul_of_one_le_right (mul_nonneg A.headNonneg (by positivity)) p)
  have e : Multiplies A ∅ (powerPiece A B j) (powerPiece A B (j+1)) := by
    rw [powerPiece]
    exact fun _ hx _ _ hy => apply_mem_map₂ _ hx hy
  have h := laws.neighbor ∅ ∅ (by simp) k k (by simp) (by simp;unfold k;omega)
    _ _ (by intro _ _ _ _;simp) e
  simp only [card_empty,Nat.sub_zero] at h
  exact h.trans (add_le_add le_rfl b)

theorem densityLow (t : TinyScale n) (laws : P2SliceInterface A) (B : StrictMax A)
    (w : totalMean L ∅ ⌊sam*n⌋₊ ≤ loss A) :
    density B.Y.Y/2 ≤ density (powerPiece A B (smallSpan n)) := by
  have h : ∀ j ≤ smallSpan n,
      density B.Y.Y-j*loss A ≤ density (powerPiece A B j) := by
    intro j hj
    induction j with
    | zero => simp [powerPiece]
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega),densityStep t laws B w j (by omega)]
  have l : loss A ≤ 2*density B.Y.Y*(n:ℝ)^(-98:ℤ) := B.tinyStart.2.2
  linarith only [h _ le_rfl,mul_le_mul_of_nonneg_left t.loss B.tinyStart.1.le,
    mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) (smallSpan n))]

theorem densityUp (t : TinyScale n) (B : StrictMax A) {j : ℕ} (hj : j ≤ smallSpan n) :
    density (powerPiece A B j) ≤ (2*n:ℝ)^j*density B.Y.Y := by
  induction j with
  | zero => simp [powerPiece]
  | succ j ih =>
    obtain ⟨h,y⟩ := t.layers A.s A.valid.2
    have e := (y (A.s+j) (mem_Icc.mpr (by omega))).2.2
    have c := Nat.choose_pos (show A.s+j ≤ n by omega)
    have d := Nat.choose_pos (show A.s+j+1 ≤ n by omega)
    rw [pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
    rw [density,density,← mul_div_assoc,div_le_div_iff₀ (by exact_mod_cast d) (by positivity)]
    have b : (n.choose (A.s+j):ℝ) ≤ 2*n.choose (A.s+j+1) := by exact_mod_cast e
    have a := mul_le_mul b (dimCap B j) (by unfold dim;positivity) (by positivity)
    simp only [Nat.add_assoc] at a
    linarith only [a]

