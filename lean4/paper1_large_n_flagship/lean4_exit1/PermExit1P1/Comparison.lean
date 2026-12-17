module

public import PermExit1P1.Price

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N n D j : ℕ} {l c L : ℝ}

namespace SpectralData
variable (S : SpectralData N D j c)

theorem priceUpper (hn : 0 < N) (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N)
    (hN : N ≤ 2*n) (hl : 4 < l) (hlog : log n ≤ l)
    (G : Fin N → Signs N → ℂ) (hb : S.analyticCost hn l G ≤ L)
    {v τ : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ τ) :
    S.spectralError hn l G S.exchangeZero v τ ≤
      relativeError N j l (combinedCost D c L) v τ := by
  obtain ⟨hL,hx,hr,_⟩ := S.costComponents hn hl G hb
  obtain ⟨_,h1,h2,h3,_⟩ := S.combine lo hi hL
  have h4 := (S.constantTerm lo hi).1
  have hl' : 0 < l := by linarith
  have ha : 0 ≤ alpha N j l := by unfold alpha beta;positivity
  have hx' := (exchangeCostBounds hn hl G).1
  have hu : 0 ≤ twoScales N l v τ := by unfold twoScales;positivity
  rw [spectralError,relativeError,mul_add,mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [← mul_div_assoc,mul_comm (combinedCost D c L) v,mul_div_assoc,mul_comm _ v]
    refine mul_le_mul_of_nonneg_left ?_ hv
    exact (add_le_add le_rfl h4).trans (by rw [← add_div]; gcongr)
  · rw [← mul_assoc,mul_comm (v^(1-1/l))]
    exact mul_le_mul_of_nonneg_right (hr.trans (by gcongr)) (by positivity)
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hu
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (frameFactor hn hN hl hlog)
      (by norm_num : (0:ℝ) ≤ 4)) hx hx' (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 ha

theorem fullCost (hn : 0 < N) (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N)
    (hl : 4 < l) (G : Fin N → Signs N → ℂ) (hb : S.analyticCost hn l G ≤ L) :
    schatten 4 (1-S.output)^4 ≤ combinedCost D c L*(l/N)^2 := by
  obtain ⟨hL,_,_,ho⟩ := S.costComponents hn hl G hb
  have h4 := (S.combine lo hi hL).2.2.2.2
  have hl' : 0 < l := by linarith
  refine (pow_le_pow_left₀ (schattenPos _ _) ho 4).trans ?_
  rw [mul_pow,beta,show (√(l/N))^4 = (l/N)^2 by
    rw [show 4=2*2 from rfl,pow_mul,sq_sqrt (by positivity)]]
  exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)

end SpectralData

end Perm86.P1
