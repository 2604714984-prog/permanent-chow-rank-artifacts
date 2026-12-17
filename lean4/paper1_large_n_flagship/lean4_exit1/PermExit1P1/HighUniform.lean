module
public import PermExit1P1.DiagonalMass

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j n : ℕ} {c l : ℝ}

def polyPrice (D : ℕ) (c : ℝ) :=
  1 + (1 + normCost D c) + (1 + normCost D c)^2

def remainderPrice (D : ℕ) (c : ℝ) :=
  tailPrice D c + (xPrice D c * (polyPrice D c * tPrice D c) + tPrice D c ^ 4)

namespace SpectralData
variable (S : SpectralData N D j c)

theorem inputHermitian : (1-S.inputT).IsHermitian := by
  have he : S.Tᴴ = S.T := by
    simp only [T,conjTranspose_sum,conjTranspose_smul,conjTranspose_mul,
      conjTranspose_conjTranspose,star_inv₀,Complex.star_def,Complex.conj_ofReal]
  change (1-S.inputT)ᴴ = _
  rw [conjTranspose_sub,conjTranspose_one,inputT,onLayer,conjTranspose_submatrix,he]

theorem inputBound (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) :
    ‖1-S.inputT‖ ≤ 1+normCost D c := by
  have hp := normCostPos D S.positive
  refine (norm_sub_le ..).trans (add_le_add ((opContract _).mp ?_)
    (opUpper _ hp.le (restrictedAction S.T ?_)))
  · intro z; rw [one_mulVec]
  intro z
  exact (sqrt_le_sqrt (S.Tenergy lo hi z)).trans (by
    rw [Real.sqrt_mul (sq_nonneg _),sqrt_sq hp.le])

theorem powerBounds (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (hN : N ≤ 2*n)
    (hl : 4 < l) (hlog : log n ≤ l) (hu : l ≤ N) :
    schatten (2*l) (cubic S.inputT-1) ≤ polyPrice D c * (tPrice D c * beta N l) ∧
    S.inputSquareᴴ = S.inputSquare ∧
    schatten (2*l) S.inputSquare ≤ (tPrice D c * beta N l)^2 ∧
    schatten 4 (1-S.output) ≤ tPrice D c * beta N l := by
  have h := S.inputHermitian
  refine ⟨?_,?_,?_,?_⟩
  · have he : cubic S.inputT - 1 =
        (1-S.inputT) + (1-S.inputT)^2 + (1-S.inputT)^3 := by unfold cubic; abel
    rw [he]
    have hp := normCostPos D S.positive
    exact (cubicSchatten _ h (S.inputBound lo hi) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (S.tFrame lo hi (Or.inl rfl) hN hl hlog hu
        (by linarith) (by linarith)) (by positivity))
  · rw [inputSquare,conjTranspose_pow,h.eq]
  · rw [inputSquare,squareSchatten _ h,show 2*(2*l) = 4*l by ring]
    exact pow_le_pow_left₀ (schattenPos ..)
      (S.tFrame lo hi (Or.inl rfl) hN hl hlog hu (by linarith) le_rfl) _
  rw [S.compression]
  exact (schattenDown S.room (by norm_num) hl.le _).trans
    (S.tFrame lo hi (Or.inr rfl) hN hl hlog hu le_rfl (by linarith))

theorem remainderUniform (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (hN : N ≤ 2*n)
    (hl : 4 < l) (hlog : log n ≤ l) (hu : l ≤ N) :
    S.remainderCost ((j:ℝ)/N) l S.actualG S.exchangeZero ≤
      remainderPrice D c * (alpha N j l*beta N l^2) := by
  obtain ⟨hg,he,hy,_⟩ := S.powerBounds lo hi hN hl hlog hu
  have hx := S.xFrame lo hi hN hl hlog hu
  have hn : 0 < N := S.degree.1.trans S.degree.2
  obtain ⟨hb,hb',_⟩ := betaSmall hn hl hu
  rw [remainderCost,highCost,he,remainderPrice,add_mul,add_mul]
  refine add_le_add (S.tailFrame lo hi hN hl hlog hu) (add_le_add ?_ ?_)
  · exact (mul_le_mul hx hg (schattenPos ..) ((schattenPos ..).trans hx)).trans (le_of_eq (by ring))
  have hh : beta N l^2 ≤ alpha N j l :=
    (pow_le_of_le_one hb.le hb' (by norm_num : 2 ≠ 0)).trans (alphaDom hn j l).1
  refine (mul_le_mul hy hy (schattenPos ..) (sq_nonneg _)).trans ?_
  calc
    _ = tPrice D c ^ 4 * (beta N l ^ 2 * beta N l ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) (by positivity)

end SpectralData

end Perm86.P1
