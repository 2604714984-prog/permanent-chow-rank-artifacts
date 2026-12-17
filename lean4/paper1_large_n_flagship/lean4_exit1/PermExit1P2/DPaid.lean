module

public import PermExit1P2.DPrices

@[expose] public section
noncomputable section
namespace Perm86.P2.Physical
open Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s j : ℕ} {R P : Flags n}

open Initial Real
variable [CharZero K] {b t : ℕ} {c : ℝ} {L : Parent K n} {I : P2BridgeInterface K n}
    {n2 : 2 ≤ n} {A : LocalInput I L n2} {Y : Space K n A.s} {r : History n}
    {v : Cursor K n A.s}

def Paid (b n d : ℕ) (w : HighConstants) (M : ℝ) (l : ℕ) (y Δ δ H T : ℝ) :=
  let D := Tall.size b d w.k
  ∀ R : ℝ, 0 ≤ R →
    (∀ N j, P1.MomentWindow n N j D l 16 M → ∀ u τ : ℝ, 0 ≤ u → 0 ≤ τ →
      P1.relativeError N j l (pair D w.γ 16 M).1 u τ ≤ R * Bill.fee n l y u τ) →
    ∃ v τ : ℝ, v ≤ y+8*Δ ∧ τ ≤ 3840*power n 1 20*Δ ∧
      δ ≤ 2*(R*Bill.fee n l y v τ+4*D*H/(n:ℝ)+T+Δ/8)

end Perm86.P2.Physical
