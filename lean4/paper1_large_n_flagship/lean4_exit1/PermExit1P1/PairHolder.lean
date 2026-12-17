module

public import PermExit1P1.TraceWeights

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N j : ℕ} {P : LayerOp N j} {l : ℝ}

theorem squarePair (A B : LayerOp N j) :
    ‖(Aᴴ*B).trace‖^2 ≤ squareMass A*squareMass B := by
  let F (t : Slice N j × Slice N j) := star (A t.1 t.2) * B t.1 t.2
  have h : (Aᴴ*B).trace = ∑ t, F t := by
    rw [Matrix.trace,Fintype.sum_prod_type,sum_comm]
    simp only [F,diag_apply,Matrix.mul_apply,conjTranspose_apply]
  rw [h]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [F,norm_mul,norm_star]
  simpa only [Fintype.sum_prod_type,squareMass] using
    sum_mul_sq_le_sq_mul_sq (univ : Finset (Slice N j × Slice N j))
      (fun t => ‖A t.1 t.2‖) (fun t => ‖B t.1 t.2‖)

theorem pairCauchy (hp : Projector P) (A B : LayerOp N j) :
    ‖normalized (P*(Aᴴ*B))‖^2 ≤ pairMass P A * pairMass P B := by
  have ht := squarePair (A*P) (B*P)
  rw [conjTranspose_mul,hp.1,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc,hp.2,Matrix.mul_assoc] at ht
  rw [pairMassEq hp,pairMassEq hp,normalized,norm_div,div_pow,div_mul_div_comm,
    Complex.norm_natCast,pow_two (N.choose j:ℝ)]
  exact div_le_div_of_nonneg_right ht (by positivity)

theorem schattenPos (A : LayerOp N j) (l : ℝ) : 0 ≤ schatten l A :=
  rpow_nonneg (div_nonneg (sum_nonneg fun i _ => rpow_nonneg
    ((posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) _) (by positivity)) _

theorem pairHolder (hp : Projector P) (hj : j ≤ N) (hl : 1 ≤ l) (A B : LayerOp N j) :
    ‖normalized (P*(Aᴴ*B))‖ ≤ densityOf P.mulVecLin.range^(1-1/l) *
      (schatten (2*l) A * schatten (2*l) B) := by
  have hv : 0 ≤ densityOf P.mulVecLin.range := by unfold densityOf; positivity
  have ha := schattenPos A (2*l)
  have hb := schattenPos B (2*l)
  apply le_of_sq_le_sq _ (by positivity)
  exact (pairCauchy hp A B).trans ((mul_le_mul (pairBound hp hj hl A) (pairBound hp hj hl B)
    (pairMassPos hp _) (by positivity)).trans (le_of_eq (by ring)))

end Perm86.P1
