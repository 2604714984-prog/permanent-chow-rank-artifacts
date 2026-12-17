module

public import PermExit1P2.TinyRanks
public import PermExit1P2.LexSlice

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] [CharZero K] {n s j : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n} {A : LocalInput I L n2} {B : StrictMax A}

namespace Tiny

open _root_.Perm86.P2.Lex

theorem room (w : prefixRoom n 3 sam) (hn : 1 ≤ (n:ℝ)) (hs : window n s) :
    Room n (s+smallSpan n) sam := by
  have a := rate.1
  have p : 1 ≤ depth n sam := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ sam*n/32)).mpr
    push_cast
    linarith [sizeBound w]
  have u : (depth n sam:ℝ) ≤ sam*n/32 := Nat.floor_le (by positivity)
  have q := prefixSmall w
  norm_num at q
  obtain ⟨_,l,r⟩ := spanBounds hn
  obtain ⟨x,y⟩ := abs_le.mp hs
  have d := Nat.cast_nonneg (α:=ℝ) (smallSpan n)
  have b : 0 ≤ power n 3 4 := by unfold power;positivity
  refine ⟨a,rate.2,p,?_⟩
  rw [Nat.cast_add]
  rcases le_total 0 ((s:ℝ)+smallSpan n-n/2) with h|h
  · rw [abs_of_nonneg h];linarith
  rw [abs_of_nonpos h];linarith

def coefficients (I : P2BridgeInterface K n) (s : ℕ) :=
  ∀ (x : Layer K n 1) (y : Layer K n s), I.mul 1 s x y=product x y

theorem neighbor (sl : P2SliceInterface A) (r : matchesRank L A.X)
    (f : coefficients I s) : Neighbor A.X s := by
  intro R P e j u t Y Z h a
  have g := sl.neighbor R P e s j u t Y Z h
    (fun x hx d y hy => by rw [f];exact a x hx d y hy)
  dsimp only
  unfold matchesRank at r
  simp only [defectMean,totalMean,nullity,r] at g
  exact g

theorem productStep (f : coefficients I (A.s+j)) :
    ∀ x ∈ A.X, ∀ y ∈ powerPiece A B j, product x y ∈ powerPiece A B (j+1) := by
  intro x hx y hy
  rw [powerPiece,← f]
  exact apply_mem_map₂ _ hx hy

