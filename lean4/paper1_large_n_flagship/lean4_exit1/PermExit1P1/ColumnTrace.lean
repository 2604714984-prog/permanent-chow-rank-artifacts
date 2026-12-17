module
public import PermExit1P1.TraceBounds

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j : ℕ} {ι : Type} [Fintype ι]

def columnOutput (j : ℕ) (u : Matrix (Slice N D) ι ℂ) (r : ℝ) : LayerOp N (j+D) :=
  (r:ℂ)⁻¹ • ∑ i, multiplyBy j (u.col i) * (multiplyBy j (u.col i))ᴴ

def columnResidual (j : ℕ) (u : Matrix (Slice N D) ι ℂ) (r s : ℝ) : LayerOp N j :=
  (s:ℂ)⁻¹ • (∑ i, (multiplyBy j (u.col i))ᴴ * cubic (columnOutput j u r) *
    multiplyBy j (u.col i)) - (1 : LayerOp N j)

theorem columnTrace (D : ℕ) (hd : 1 ≤ D) (c_Q Cwin Cmom : ℝ)
    (pos : 0 < c_Q ∧ 0 < Cwin ∧ 0 < Cmom) :
    let w := chosenPair D hd c_Q Cwin Cmom pos
    ∀ n ≥ w.2, ∀ N j l : ℕ, MomentWindow n N j D l Cwin Cmom →
    ∀ (u : Matrix (Slice N D) ι ℂ) (P : LayerOp N j),
      let Q := u*uᴴ
      let r := Q.trace.re * (Nat.choose (j+D) D : ℝ) / N.choose D
      let s := Q.trace.re * (Nat.choose (N-j) D : ℝ) / N.choose D
      let X := columnResidual j u r s
      Pᴴ = P → P*P = P → Q ≤ 1 →
      (∀ i k, stars Q i = stars Q k) → c_Q*(N:ℝ)^D ≤ Q.trace.re →
      ‖normalized (P*X)‖ ≤ relativeError N j l w.1 (densityOf P.mulVecLin.range) (meanMix P) ∧
      ‖normalized X‖ ≤ w.1*((l:ℝ)/N)^2 := by
  intro w n hn N j l h u P Q r s X ph pp hq hs ht
  let e := (Fintype.equivFin ι).symm
  let a := u.submatrix id e
  have he : a*aᴴ = Q := by
    unfold a
    rw [conjTranspose_submatrix,submatrix_mul_equiv]
    rfl
  have hj := h.2.2.1
  let S : SpectralData N D j c_Q :=
    ⟨⟨hd,by omega⟩,hj,pos.1,Fintype.card ι,a,by rw [he];exact Matrix.le_iff.mp hq,
      by rw [he];exact hs,by rw [he];exact ht⟩
  have hQ : S.Q = Q := he
  have hp : S.plus = r := by
    change S.Q.trace.re * ((j+D).choose D:ℝ) / N.choose D = r
    rw [hQ]
  have hm : S.minus = s := by
    change S.Q.trace.re * ((N-j).choose D:ℝ) / N.choose D = s
    rw [hQ]
  have hb (i) : S.B i = multiplyBy j (u.col (e i)) := rfl
  have ho : S.output = columnOutput j u r := by
    simp only [SpectralData.output,SpectralData.push,Matrix.mul_one,hb,hp,columnOutput]
    rw [← Equiv.sum_comp e (fun i => multiplyBy j (u.col i) * (multiplyBy j (u.col i))ᴴ)]
  have hx : S.residual = X := by
    unfold X columnResidual
    rw [SpectralData.residual,SpectralData.pull,ho,hm]
    simp only [hb]
    rw [← Equiv.sum_comp e (fun i => (multiplyBy j (u.col i))ᴴ *
      cubic (columnOutput j u r) * multiplyBy j (u.col i))]
  rw [← hx]
  exact (traceBounds D hd c_Q Cwin Cmom pos).choose_spec.2.choose_spec.2 n hn N j l h S P ⟨ph,pp⟩

end Perm86.P1
