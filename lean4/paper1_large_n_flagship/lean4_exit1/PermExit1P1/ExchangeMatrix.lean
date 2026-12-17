module

public import PermExit1P1.JointCharge

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N j : ℕ} {P : LayerOp N j} {p l : ℝ}

def exchangeSymbol (G : Fin N → Signs N → ℂ) (e : Signs N) :=
  ∑ i, addSymbol i e * G i e

def exchangeMatrix (j : ℕ) (p : ℝ) (G : Fin N → Signs N → ℂ) :=
  representation (restrictFrame j p) (exchangeSymbol G)

theorem traceReal (P A : LayerOp N j) (ph : Pᴴ = P) (ha : Aᴴ = A) :
    ((normalized (P*A)).re:ℂ) = normalized (P*A) := by
  have he : star (normalized (P*A)) = normalized (P*A) := by
    rw [normalized,star_div₀,← trace_conjTranspose,conjTranspose_mul,ph,ha,
      trace_mul_comm,star_natCast]
  exact Complex.conj_eq_iff_re.mp he

theorem exchangeIdentity (hp : Projector P) (h : p ∈ Set.Icc (0:ℝ) 1)
    (G : Fin N → Signs N → ℂ) :
    normalized (P * exchangeMatrix j p G) = ∑ i, rowTrace P p i (G i) := by
  simp only [normalized,exchangeMatrix,representation,exchangeSymbol,Finset.mul_sum,
    Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,Finset.sum_div,rowTrace]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [Finset.sum_mul, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [weightAt,traceReal P _ hp.1 (restrictPositive h _).1.eq,normalized]
  ring

def twoScales (N : ℕ) (l v τ : ℝ) :=
  min (√l*τ^(1-1/l)) ((1+√l/√(√N))*τ^(3/4:ℝ)*v^(1/4-1/l))

theorem jointAlgebra (hn : 0 < N) (l v τ K : ℝ) (ht : 0 ≤ τ) :
    4 * ((N*τ)^(3/4:ℝ) * (v^(1/4-1/l) *
      (((N:ℝ)+1)^(1/l)*(K/N*(√(√N)+√l))))) =
      4*((N:ℝ)+1)^(1/l)*K*((1+√l/√(√N))*τ^(3/4:ℝ)*v^(1/4-1/l)) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have he : (N:ℝ)^(3/4:ℝ) = N/√(√N) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,
      show (3/4:ℝ) = 1 - 1/2*(1/2) by norm_num,rpow_sub hp,Real.rpow_one]
  rw [Real.mul_rpow hp.le ht,he]
  field_simp

theorem singleExchange (hp : Projector P) (hn : 0 < N) (hj : j ≤ N)
    (h : p ∈ Set.Icc (0:ℝ) 1) (he : (N:ℝ)*p = j) (hl : 4 < l)
    (G : Fin N → Signs N → ℂ) (hg : ∀ i e, G i (siteFlip i e) = G i e)
    {K : ℝ} (hk : 0 ≤ K)
    (hr : ∀ i, signLp l (G i) ≤ K/N*√l)
    (hg4 : magnitudeLp l (jointValue G) ≤ K/N*(√(√N)+√l)) :
    ‖normalized (P * exchangeMatrix j p G)‖ ≤
      4*((N:ℝ)+1)^(1/l)*K*twoScales N l (densityOf P.mulVecLin.range) (meanMix P) := by
  have ht : 0 ≤ meanMix P := by unfold meanMix; positivity
  have hv : 0 ≤ densityOf P.mulVecLin.range := by unfold densityOf; positivity
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  rw [exchangeIdentity hp h,twoScales,mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ((rowCharge hp hn hj h he hl G hg (by positivity) hr).trans
    (le_of_eq ?_)) ?_
  · field_simp
  rw [← jointAlgebra hn l _ _ K ht]
  exact (jointCharge hp hn hj h he hl G hg).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg4 (by positivity))
        (by positivity)) (by positivity)) (by norm_num))

end Perm86.P1
