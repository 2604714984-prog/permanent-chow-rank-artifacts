module
public import PermExit1P1.ActualRows

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j n q u v : ℕ} {c l B : ℝ}

def seriesCost (D : ℕ) := ∑ u ∈ range (D+1), ∑ v ∈ range (D-u+1), typeCost u v

theorem seriesNonneg (D : ℕ) : 0 ≤ seriesCost D :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => typeCostNonneg _ _

theorem seriesBound (hn : 0 < N) (hl : 4 < l) (Q : LayerOp N D) (hq : contractive Q)
    (b : ℕ → ℕ → ℂ) (h : ∀ u v, u+v ≤ D → ‖b u v‖*(N:ℝ)^D*beta N l^(u+v) ≤ B) :
    LBound (4*l) (seriesCost D * B) (seriesForm Q b) := by
  unfold seriesForm seriesCost
  simp only [Finset.sum_mul]
  refine boundSum (by linarith) _ (fun u e => ∑ v ∈ range (D-u+1), b u v * typeForm Q u v e)
    _ fun u hu => ?_
  refine boundSum (by linarith) _ (fun v e => b u v * typeForm Q u v e) _ fun v hv => ?_
  rw [mem_range] at hu hv
  have hs : u+v ≤ D := by omega
  refine ((typeBound hn hl hs Q hq).scale (b u v)).inc (by linarith) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h u v hs) (typeCostNonneg _ _))
  ring

theorem betaSmall (hn : 0 < N) (hl : 4 < l) (hu : l ≤ N) :
    0 < beta N l ∧ beta N l ≤ 1 ∧ 1/(N:ℝ) ≤ beta N l^2 := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hl' : 0 < l := by linarith
  unfold beta
  rw [sq_sqrt (by positivity)]
  refine ⟨by positivity,Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩,?_⟩
  · rw [one_pow];exact (div_le_one hp).mpr hu
  gcongr; linarith

theorem alphaDom (hn : 0 < N) (j : ℕ) (l : ℝ) :
    beta N l ≤ alpha N j l ∧ delta N j ≤ alpha N j l :=
  ⟨le_add_of_nonneg_left (deltaPos j hn).le,le_add_of_nonneg_right (sqrt_nonneg _)⟩

namespace SpectralData
variable (S : SpectralData N D j c)

theorem tSeries (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (hq : q = j ∨ q = j+D)
    (hl : 4 < l) (hu : l ≤ N) :
    LBound (4*l) (seriesCost D * (baseCost D c * beta N l))
      (seriesForm S.Q (dropLow (S.tCoef q))) := by
  have hn : 0 < N := S.degree.1.trans S.degree.2
  obtain ⟨hb,hb',_⟩ := betaSmall hn hl hu
  have hc := basePos D S.positive
  refine seriesBound hn hl _ S.coefficient.2.2.1 _ fun u v hs => ?_
  rw [dropLow]
  split
  · simp only [norm_zero,zero_mul]; positivity
  next h =>
    refine mul_le_mul (S.tNorm lo hi hq hs) ?_ (by positivity) hc.le
    exact pow_le_of_le_one hb.le hb' (by omega)

theorem xSeries (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N)
    (hl : 4 < l) (hu : l ≤ N) :
    LBound (4*l) (seriesCost D * (gainCost D c * (alpha N j l * beta N l)))
      (seriesForm S.Q (dropLow S.xCoef)) := by
  have hn : 0 < N := S.degree.1.trans S.degree.2
  obtain ⟨hb,hb',_⟩ := betaSmall hn hl hu
  obtain ⟨h1,h2⟩ := alphaDom hn j l
  have ha := hb.trans_le h1
  have hc := gainPos D S.positive
  refine seriesBound hn hl _ S.coefficient.2.2.1 _ fun u v hs => ?_
  rw [dropLow]
  split
  · simp only [norm_zero,zero_mul]; positivity
  next h =>
    by_cases h0 : u+v = 1
    · rw [h0,pow_one,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((S.evenGain lo hi hs ⟨0,by omega⟩).trans
        (mul_le_mul_of_nonneg_left h2 hc.le)) hb.le
    refine mul_le_mul (S.xNorm lo hi hs) ?_ (by positivity) hc.le
    exact (pow_le_pow_of_le_one hb.le hb' (show 2 ≤ u+v by omega)).trans (by
      rw [sq];gcongr)

theorem tailSeries (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N)
    (hl : 4 < l) (hu : l ≤ N) :
    LBound (4*l) (seriesCost D * (gainCost D c * (alpha N j l * beta N l^2)))
      (seriesForm S.Q S.tailCoef) := by
  have hn : 0 < N := S.degree.1.trans S.degree.2
  obtain ⟨hb,hb',_⟩ := betaSmall hn hl hu
  obtain ⟨h1,h2⟩ := alphaDom hn j l
  have ha := hb.trans_le h1
  have hc := gainPos D S.positive
  refine seriesBound hn hl _ S.coefficient.2.2.1 _ fun u v hs => ?_
  rw [tailCoef,dropSwap,dropLow]
  split_ifs with he ht
  · simp only [norm_zero,zero_mul]; positivity
  · simp only [norm_zero,zero_mul]; positivity
  by_cases h0 : u+v = 2
  · rw [h0,← mul_assoc]
    have hv : Even v := by
      rcases (show v = 0 ∨ v = 2 by omega) with h|h
      · exact ⟨0,h⟩
      exact ⟨1,h⟩
    exact mul_le_mul_of_nonneg_right ((S.evenGain lo hi hs hv).trans
      (mul_le_mul_of_nonneg_left h2 hc.le)) (sq_nonneg _)
  refine mul_le_mul (S.xNorm lo hi hs) ?_ (by positivity) hc.le
  exact (pow_le_pow_of_le_one hb.le hb' (show 3 ≤ u+v by omega)).trans (by
    rw [show 3=2+1 from rfl,pow_succ,mul_comm];gcongr)

end SpectralData

end Perm86.P1
