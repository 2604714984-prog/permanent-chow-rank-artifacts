module

public import PermExit1P1.Window

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N D j : ℕ} {c : ℝ}

theorem spectralInput (hd : 1 ≤ D ∧ D ≤ N) (hj : j+D ≤ N) (hc : 0 < c)
    (Q : LayerOp N D) (hp : Q.PosSemidef) (hu : Q ≤ 1)
    (hs : ∀ i i', stars Q i = stars Q i') (ht : c*(N:ℝ)^D ≤ Q.trace.re) :
    ∃ S : SpectralData N D j c, S.Q = Q := by
  let H := CFC.sqrt Q
  have hh : Hᴴ = H := (CFC.sqrt_nonneg Q).posSemidef.1.eq
  have h2 : H*H = Q := by rw [← sq]; exact CFC.sq_sqrt Q hp.nonneg
  let e := (Fintype.equivFin (Slice N D)).symm
  let u := H.submatrix id e
  have he : u*uᴴ = Q := by
    unfold u
    rw [conjTranspose_submatrix,submatrix_mul_equiv,hh,h2]
    rfl
  exact ⟨⟨hd,hj,hc,_,u,by rw [he];exact Matrix.le_iff.mp hu,by rw [he]; exact hs,
    by rw [he]; exact ht⟩,he⟩

theorem designInput (hd : 1 ≤ D ∧ D ≤ N) (hj : j+D ≤ N) (γ : ℝ) (hg : 0 < γ)
    (E : RowBasis N D) (inside : (fun _ => γ*(N:ℝ)^(D-1) : Fin N → ℝ) ∈
      interior (convexHull ℝ (degreeSet E))) (Y : Space N j) :
    ∃ (s : Fin N → ℝ) (S : SpectralData N D j (γ/D)),
      S.Q.mulVecLin.range ≤ scaledSpace s E.matᴴ.mulVecLin.range ∧
      (∀ i, stars S.Q i = ((γ*(N:ℝ)^(D-1):ℝ):ℂ)) ∧
      finrank ℂ (productSpace (scaledSpace s E.matᴴ.mulVecLin.range) (scaledSpace s Y)) =
        finrank ℂ (productSpace E.matᴴ.mulVecLin.range Y) := by
  obtain ⟨s,_,Q,_,_,_,hp,hu,hs,ht,hr,he⟩ := part1_1 hd hj γ hg E inside Y
  have hD := hd.1
  have htr : γ/D*(N:ℝ)^D ≤ Q.trace.re := by
    rw [ht,Complex.ofReal_re]
    exact le_of_eq (by ring)
  obtain ⟨S,hS⟩ := spectralInput hd hj (by positivity) Q hp hu
    (fun i j => (hs i).trans (hs j).symm) htr
  exact ⟨s,S,hS.symm ▸ hr,by rw [hS];exact hs,he⟩

end Perm86.P1
