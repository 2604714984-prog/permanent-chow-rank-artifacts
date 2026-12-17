module

public import PermExit1P1.PairHolder

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N j : ℕ} {P : LayerOp N j} {l : ℝ}

theorem unitSchatten (hj : j ≤ N) (l : ℝ) :
    schatten l (1 : LayerOp N j) = 1 := by
  let A : LayerOp N j := 1
  let h := posSemidef_conjTranspose_mul_self A
  have he (i) : sqEig A i = 1 := by
    have hh := h.1.conjStarAlgAut_star_eigenvectorUnitary
    conv_lhs at hh =>
      arg 2
      rw [show Aᴴ*A = 1 by simp [A]]
    rw [map_one] at hh
    have eq := congrArg (fun B : LayerOp N j => B i i) hh
    simp only [Matrix.one_apply_eq,diagonal_apply_eq] at eq
    change (1:ℂ) = (sqEig A i:ℂ) at eq
    exact_mod_cast eq.symm
  have hn : (N.choose j:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  change schatten l A = 1
  simp [schatten,he,div_self hn]

theorem oneHolder (hp : Projector P) (hj : j ≤ N) (hl : 1 ≤ l) (A : LayerOp N j) :
    ‖normalized (P*A)‖ ≤ densityOf P.mulVecLin.range^(1-1/l)*schatten (2*l) A := by
  simpa only [conjTranspose_one,one_mul,unitSchatten hj] using pairHolder hp hj hl 1 A

theorem fourthMass (A : LayerOp N j) :
    schatten 4 A ^ 4 = squareMass (Aᴴ*A) / N.choose j := by
  let h := posSemidef_conjTranspose_mul_self A
  let U := Unitary.conjStarAlgAut ℂ _ h.1.eigenvectorUnitary
  let d (i : Slice N j) := (sqEig A i:ℂ)
  have e : Aᴴ*A = U (diagonal d) := h.1.spectral_theorem
  have he := squareTrace (Aᴴ*A)
  conv_lhs at he => rw [h.1.eq,← pow_two,e,← map_pow,diagonal_pow]
  unfold U at he
  rw [Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,
    trace_diagonal] at he
  have h1 : ∑ i, (sqEig A i)^2 = squareMass (Aᴴ*A) := by
    simp only [Pi.pow_apply,d,← Complex.ofReal_pow,← Complex.ofReal_sum] at he
    exact Complex.ofReal_injective he
  unfold schatten
  rw [sliceCard,show (4:ℝ)/2 = 2 by norm_num]
  simp only [Real.rpow_ofNat,h1]
  rw [← Real.rpow_mul_natCast (by unfold squareMass;positivity)]
  norm_num

theorem SpectralData.lossSchatten {D : ℕ} {c : ℝ} (S : SpectralData N D j c) :
    S.fullLoss = schatten 4 (1-S.output) ^ 4 := by
  rw [fourthMass,conjTranspose_sub,conjTranspose_one,S.outputPos.1.eq,fullLoss,pow_two]

end Perm86.P1
