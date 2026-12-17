module
public import PermExit1P1.HighUniform
public import PermExit1P1.RowUniform

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j n : ℕ} {c l w m : ℝ}

def uniformPrice (D : ℕ) (c : ℝ) :=
  max (rowPrice D c) (max (remainderPrice D c) (tPrice D c))

def windowStart (D : ℕ) (w m : ℝ) := max (boundaryIndex D w) ⌈(8*m)^4⌉₊

theorem startPos (D : ℕ) (w m : ℝ) : 1 ≤ windowStart D w m := by
  unfold windowStart boundaryIndex; omega

theorem windowOrder (hm : 0 < m) (hn : windowStart D w m ≤ n) (hN : (n:ℝ)/2 ≤ N)
    (hl : l ≤ m*√n*log n) : l ≤ N := by
  have hp : (0:ℝ) < n := by exact_mod_cast (startPos _ _ _).trans hn
  have ht : (8*m)^4 ≤ (n:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (max_le_iff.mp hn).2)
  have h := Real.rpow_le_rpow (by positivity) ht (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast_mul (by positivity),Nat.cast_ofNat,show (4:ℝ)*(1/4)=1 by norm_num,
    Real.rpow_one] at h
  have he := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/4)
  refine hl.trans (le_trans ?_ hN)
  calc
    _ ≤ m*√n*((n:ℝ)^(1/4:ℝ)/(1/4)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = (8*m * (n:ℝ)^(1/4:ℝ) * √n)/2 := by ring
    _ ≤ ((n:ℝ)^(1/4:ℝ) * (n:ℝ)^(1/4:ℝ) * √n)/2 := by gcongr
    _ = _ := by rw [← Real.rpow_add hp,show (1:ℝ)/4+1/4 = 1/2 by norm_num,
      ← Real.sqrt_eq_rpow,Real.mul_self_sqrt hp.le]

theorem pricePositive (D : ℕ) (hc : 0 < c) : 0 < uniformPrice D c := by
  have hh := gainPos D hc
  exact lt_of_lt_of_le (by unfold rowPrice matrixPrice; positivity) (le_max_left _ _)

theorem combinedPositive (D : ℕ) (hc : 0 < c) : 0 < combinedCost D c (uniformPrice D c) := by
  have hu := pricePositive D hc
  have hs := slotsNonneg D
  have hz := zeroCostNonneg D D
  have h : 0 ≤ operatorCost D c := by unfold operatorCost siteCost; positivity
  have hb : 0 ≤ cubicCost (operatorCost D c) := by dsimp only [cubicCost];positivity
  dsimp only [combinedCost,commutatorCost]
  positivity

namespace SpectralData
variable (S : SpectralData N D j c)

theorem uniformAnalyticCost (hn : 0 < N) (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N)
    (hN : N ≤ 2*n) (hl : 4 < l) (hlog : log n ≤ l) (hu : l ≤ N) :
    S.analyticCost hn l S.actualG ≤ uniformPrice D c := by
  have hb := (betaSmall hn hl hu).1
  have ha := hb.trans_le (alphaDom hn j l).1
  rw [analyticCost,uniformPrice]
  exact max_le_max ((div_le_iff₀ ha).mpr (S.rowUniform hn lo hi hN hl hlog))
    (max_le_max ((div_le_iff₀ (by positivity)).mpr (S.remainderUniform lo hi hN hl hlog hu))
      ((div_le_iff₀ hb).mpr (S.powerBounds lo hi hN hl hlog hu).2.2.2))

end SpectralData

theorem uniformWindow (D : ℕ) (c w m : ℝ) (pos : 0 < c ∧ 0 < w ∧ 0 < m) :
    ∃ L : ℝ, 0 < L ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∀ n ≥ n₀, ∀ (N j : ℕ) (l : ℝ), (n:ℝ)/2 ≤ N → N ≤ 2*n →
      |(j:ℝ)-N/2| ≤ w*(n:ℝ)^(3/4:ℝ) → 4 < l → log n ≤ l → l ≤ m*√n*log n →
      ∀ S : SpectralData N D j c, ∃ G : Fin N → Signs N → ℂ,
        (∀ i e, G i (siteFlip i e) = G i e) ∧
        S.analyticCost (S.degree.1.trans S.degree.2) l G ≤ L := by
  refine ⟨uniformPrice D c,pricePositive D pos.1,windowStart D w m,startPos ..,?_⟩
  intro n hn N j l hN hN' hj hl hlog hu S
  obtain ⟨hp,lo,hi⟩ := centralBand pos.2.1 (max_le_iff.mp hn).1 hN hj
  exact ⟨S.actualG,S.flipG,S.uniformAnalyticCost hp lo hi hN' hl hlog
    (windowOrder pos.2.2 hn hN hu)⟩

end Perm86.P1
