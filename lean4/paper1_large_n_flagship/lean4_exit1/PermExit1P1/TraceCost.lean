module

public import PermExit1P1.HighTerms

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N D j : ℕ} {P : LayerOp N j} {l c : ℝ}

def rowMax (hn : 0 < N) (l : ℝ) (G : Fin N → Signs N → ℂ) :=
  univ.sup' (show (univ : Finset (Fin N)).Nonempty from ⟨⟨0,hn⟩,mem_univ _⟩)
    (fun i => signLp l (G i))

def exchangeCost (hn : 0 < N) (l : ℝ) (G : Fin N → Signs N → ℂ) :=
  max (rowMax hn l G * N / √l)
    (magnitudeLp l (jointValue G)*N/(√(√N)+√l))

theorem exchangeCostBounds (hn : 0 < N) (hl : 4 < l) (G : Fin N → Signs N → ℂ) :
    let K := exchangeCost hn l G
    0 ≤ K ∧ (∀ i, signLp l (G i) ≤ K/N*√l) ∧
    magnitudeLp l (jointValue G) ≤ K/N*(√(√N)+√l) := by
  intro K
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hl' : 0 < l := by linarith
  have h1 : rowMax hn l G * N / √l ≤ K := le_max_left _ _
  have h2 : magnitudeLp l (jointValue G)*N/(√(√N)+√l) ≤ K := le_max_right _ _
  have h3 : 0 ≤ magnitudeLp l (jointValue G) := rpow_nonneg (sum_nonneg fun e _ =>
    mul_nonneg (by unfold atom;positivity) (rpow_nonneg (jointPos G e) _)) _
  refine ⟨(by positivity : 0 ≤ magnitudeLp l (jointValue G)*N/(√(√N)+√l)).trans h2,
    fun i => ?_,?_⟩
  · have he : signLp l (G i) ≤ rowMax hn l G :=
      Finset.le_sup' (fun k => signLp l (G k)) (mem_univ i)
    refine he.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    exact (div_le_iff₀ (by positivity)).mp h1
  · rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    exact (div_le_iff₀ (by positivity)).mp h2

namespace SpectralData
variable (S : SpectralData N D j c)

theorem residualHermitian : S.residualᴴ = S.residual := by
  have he : (cubic S.output)ᴴ = cubic S.output := by
    simp only [cubic,conjTranspose_add,conjTranspose_pow,conjTranspose_one,conjTranspose_sub,
      S.outputPos.1.eq]
  simp only [residual,pull,conjTranspose_sub,conjTranspose_one,conjTranspose_smul,
    conjTranspose_sum,conjTranspose_mul,he,conjTranspose_conjTranspose,Matrix.mul_assoc,
    star_inv₀,Complex.star_def,Complex.conj_ofReal]

theorem residualReal (hp : Projector P) :
    ‖normalized (P*S.residual)‖ = |S.projectedLoss P| := by
  have he := traceReal P S.residual hp.1 S.residualHermitian
  conv_lhs => rw [← he,Complex.norm_real,Real.norm_eq_abs]
  rfl

def spectralError (hn : 0 < N) (l : ℝ) (G : Fin N → Signs N → ℂ) (a : ℂ) (v τ : ℝ) :=
  (commutatorCost D c/N+‖a‖)*v +
    v^(1-1/l) * S.remainderCost ((j:ℝ)/N) l G a +
    4*((N:ℝ)+1)^(1/l)*exchangeCost hn l G*twoScales N l v τ

end SpectralData

end Perm86.P1
