module

public import PermExit1P2.GBoard
public import PermExit1P2.GQuad
public import PermExit1P2.GGrading
public import PermExit1P2.GNeighbor
public import PermExit1.F3Odd
public import PermExit1P2.DMixNumeric

@[expose] public section
noncomputable section
namespace Perm86.P2.Ground
open Finset Module Submodule
universe u
variable {K : Type u} [Field K] {n j s k : ℕ}

variable [CharZero K] {L : Parent K n} {n2 : 2 ≤ n}

theorem dimWide (A : LocalInput (bridge K n) L n2) (h : 1 ≤ n) :
    dim (slotSpan L univ) ≤ (PermExit1.width L h : ℝ) := by
  rw [slotRanks A (columns L n2) univ]
  have b := Submodule.finrank_le (Lex.cols A.X univ)
  rw [Subspace.dual_finrank_eq] at b
  have e : A.X = PermExit1.Phi L 1 h := dite_eq_left h
  rw [e] at b ⊢
  unfold dim PermExit1.width
  exact_mod_cast b

theorem odd (A : LocalInput (bridge K n) L n2) :
    (grading K n).OddInput DMix.seed A := by
  intro hn w
  have h : 1 ≤ n := by omega
  have u : n ≤ 16 * PermExit1.width L h := by
    exact_mod_cast (w.trans (mul_le_mul_of_nonneg_left (dimWide A h) (by norm_num)))
  have hn' : Classical.choose PermExit1.F3.rationalZ.2 ≤ n := hn
  obtain ⟨d,hd,Z,b,i,p⟩ := PermExit1.F3.absorb13_15 K n hn' L u
  refine ⟨d,by simpa only [oddDegree,mem_insert,mem_singleton] using hd,Z,b,?_⟩
  have e : A.X = PermExit1.Phi L 1 h := dite_eq_left h
  rw [e]
  exact ⟨i,p⟩

theorem spanRoom (hn : 16 ≤ n) :
    smallSpan n + 2 ≤ n := by
  have e : (16:ℝ) ≤ n := by exact_mod_cast hn
  have b : Real.sqrt n ≤ (n:ℝ)-3 :=
    (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  have c : (⌊Real.sqrt n⌋₊ : ℝ)+1+2 ≤ n := by
    linarith [Nat.floor_le (Real.sqrt_nonneg n)]
  unfold smallSpan
  exact_mod_cast c

end Perm86.P2.Ground
