module

public import PermExit1P1.Band

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N D j : ℕ} {l c : ℝ}

def beta (N : ℕ) (l : ℝ) := √(l/N)
def alpha (N j : ℕ) (l : ℝ) := (|(j:ℝ)-N/2|+1)/N + beta N l

def relativeError (N j : ℕ) (l C v τ : ℝ) :=
  C*(v/N + alpha N j l*beta N l^2*v^(1-1/l) + alpha N j l*twoScales N l v τ)

def combinedCost (D : ℕ) (c L : ℝ) :=
  1+commutatorCost D c + 2*zeroCost D D + L + 4*exp 2*L + L^4

namespace SpectralData
variable (S : SpectralData N D j c)

def analyticCost (hn : 0 < N) (l : ℝ) (G : Fin N → Signs N → ℂ) :=
  max (exchangeCost hn l G / alpha N j l) (max
    (S.remainderCost ((j:ℝ)/N) l G S.exchangeZero / (alpha N j l*beta N l^2))
    (schatten 4 (1-S.output) / beta N l))

theorem costComponents (hn : 0 < N) (hl : 4 < l)
    (G : Fin N → Signs N → ℂ) {L : ℝ} (hb : S.analyticCost hn l G ≤ L) :
    0 ≤ L ∧ exchangeCost hn l G ≤ L * alpha N j l ∧
    S.remainderCost ((j:ℝ)/N) l G S.exchangeZero ≤ L * (alpha N j l * beta N l^2) ∧
    schatten 4 (1-S.output) ≤ L * beta N l := by
  have hl' : 0 < l := by linarith
  have hp : 0 < beta N l := by unfold beta; positivity
  have ha : 0 < alpha N j l := by unfold alpha; positivity
  rw [analyticCost,max_le_iff,max_le_iff,div_le_iff₀ ha,div_le_iff₀ (by positivity),
    div_le_iff₀ hp] at hb
  have he := (exchangeCostBounds hn hl G).1.trans hb.1
  exact ⟨nonneg_of_mul_nonneg_left he ha,hb⟩

include S in
theorem combine (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) {L : ℝ} (hl : 0 ≤ L) :
    0 < combinedCost D c L ∧
    commutatorCost D c + 2*zeroCost D D ≤ combinedCost D c L ∧
    L ≤ combinedCost D c L ∧ 4*exp 2*L ≤ combinedCost D c L ∧
    L^4 ≤ combinedCost D c L := by
  have he : 0 < commutatorCost D c := (orderedCommutator S lo hi).1
  have hh := zeroCostNonneg D D
  have h1 : 0 ≤ 4*exp 2*L := by positivity
  have h2 : 0 ≤ L^4 := by positivity
  unfold combinedCost
  constructor
  · positivity
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end SpectralData

end Perm86.P1
