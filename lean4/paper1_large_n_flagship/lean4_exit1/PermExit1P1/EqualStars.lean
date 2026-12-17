module

public import PermExit1P1.Scaling

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


variable {N D j : ℕ}

def singularSet {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) : Set ℝ :=
  Set.range fun i => Real.sqrt ((posSemidef_conjTranspose_mul_self B).1.eigenvalues i)

theorem RowBasis.designSpectrum (E : RowBasis N D) (s : Fin N → ℝ) :
    spectrum ℂ (E.design s) ⊆ {0} ∪
      {z | ∃ σ ∈ singularSet (E.scaled s), z = ((σ^2/(1+σ^2):ℝ):ℂ)} := by
  let B := E.scaled s
  let h := posSemidef_conjTranspose_mul_self B
  let U := Unitary.conjStarAlgAut ℂ _ h.1.eigenvectorUnitary
  let d := h.1.eigenvalues
  let v (i) := ((d i / (1+d i):ℝ):ℂ)
  let A := 1 + Bᴴ*B
  have ha : A.PosDef := PosDef.one.add_posSemidef h
  have he : Bᴴ*B = U (diagonal (fun i => (d i:ℂ))) := h.1.spectral_theorem
  have hh : A * U (diagonal v) = Bᴴ*B := by
    unfold A
    rw [he,← map_one U, ← map_add,← map_mul, ← diagonal_one,diagonal_add,
      diagonal_mul_diagonal]
    congr 2
    funext i
    have hp : 0 ≤ d i := h.eigenvalues_nonneg i
    unfold v
    norm_cast
    exact mul_div_cancel₀ _ (by positivity)
  have hq : E.design s = U (diagonal v) := by
    have heq : A * E.design s = Bᴴ*B := E.designResolvent s
    exact ha.isUnit.mul_left_cancel (heq.trans hh.symm)
  intro z hz
  right
  rw [hq] at hz
  have hx : z ∈ Set.range v := by
    simpa [U] using hz
  obtain ⟨i,rfl⟩ := hx
  refine ⟨Real.sqrt (d i),⟨i,rfl⟩,?_⟩
  rw [Real.sq_sqrt (h.eigenvalues_nonneg i)]

theorem part1_1 (hd : 1 ≤ D ∧ D ≤ N) (_hj : j+D ≤ N) (γ : ℝ) (_hγ : 0 < γ)
    (E : RowBasis N D) (inside : (fun _ => γ*(N:ℝ)^(D-1) : Fin N → ℝ) ∈
      interior (convexHull ℝ (degreeSet E))) (Y : Space N j) :
    ∃ (s : Fin N → ℝ) (Λ Q : LayerOp N D),
      Λ = scaling D s ∧ Q = Λ * E.matᴴ * (1 + E.mat * Λ^2 * E.matᴴ)⁻¹ * E.mat * Λ ∧
      spectrum ℂ Q ⊆ {0} ∪ {z | ∃ σ ∈ singularSet (E.mat * Λ), z = ((σ^2/(1+σ^2):ℝ):ℂ)} ∧
      Q.PosSemidef ∧ Q ≤ 1 ∧
      (∀ i, stars Q i = ((γ*(N:ℝ)^(D-1):ℝ):ℂ)) ∧
      Q.trace = ((γ*(N:ℝ)^D/D:ℝ):ℂ) ∧
      Q.mulVecLin.range ≤ scaledSpace s E.matᴴ.mulVecLin.range ∧
      finrank ℂ (productSpace (scaledSpace s E.matᴴ.mulVecLin.range) (scaledSpace s Y)) =
        finrank ℂ (productSpace E.matᴴ.mulVecLin.range Y) := by
  obtain ⟨s,hs⟩ := E.minimum inside
  have he := E.equalAtMin _ s hs
  refine ⟨s,scaling D s,E.design s,rfl,?_,E.designSpectrum s,E.designPos s,
    E.designLe s,he,?_,E.designRange s,sameProductRanks s _ Y⟩
  · unfold RowBasis.design RowBasis.gram RowBasis.scaled
    simp only [conjTranspose_mul,scalingStar,pow_two,Matrix.mul_assoc]
  · have e := traceStars (E.design s)
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    have hp : (D:ℂ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    apply mul_left_cancel₀ hp
    rw [← e,Complex.ofReal_div,Complex.ofReal_natCast,mul_div_cancel₀ _ hp]
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,
      Complex.ofReal_natCast]
    conv_rhs => rw [← Nat.sub_add_cancel hd.1,pow_succ]
    ring

end Perm86.P1
