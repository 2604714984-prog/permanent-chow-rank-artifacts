module

public import PermP4Grassmann.Valuation
public import PermP4Grassmann.Echelon
public import PermP4Grassmann.Polarization
public import Mathlib.Algebra.CharP.Algebra
public import PermP4Grassmann.Loci

/-! Valuative transfer of the two projected rank bounds. Over the valuation
ring we only form the polarization of the integral sum and the two quotient
matrices. The individual terms are used only over the fraction field. -/
@[expose] public section
noncomputable section
namespace PermP4Grassmann
open Matrix MvPolynomial Module IsLocalRing

section Functoriality
variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

theorem proj_map (f : R →+* S) (A : Matrix (Cell n) (Cell n) R) :
    (proj A).map f = proj (A.map f) := by
  ext x y
  simp [proj,apply_ite f]

theorem cat3_map (f : R →+* S) (P : Poly R 3) :
    (cat3 P).map f = cat3 (MvPolynomial.map f P) := by
  ext x y
  simp only [cat3, Matrix.map_apply, of_apply, pderiv_map, constantCoeff_map]

theorem cat4_map (f : R →+* S) (P : Poly R 4) :
    (cat4 P).map f = cat4 (MvPolynomial.map f P) := by
  ext x y
  simp only [cat4, Matrix.map_apply, of_apply, pderiv_map, constantCoeff_map]

theorem polarized3_map (f : R →+* S) (P : Poly R 3) (B : Matrix (Cell 3) (Cell 3) R) :
    (cat3 P * (proj B)ᵀ).map f =
      cat3 (MvPolynomial.map f P) * (proj (B.map f))ᵀ := by
  rw [Matrix.map_mul, cat3_map, ← proj_map]
  rfl

theorem polarized4_map (f : R →+* S) (P : Poly R 4) (A B : Matrix (Cell 4) (Cell 4) R) :
    (proj A * cat4 P * (proj B)ᵀ).map f =
      proj (A.map f) * cat4 (MvPolynomial.map f P) * (proj (B.map f))ᵀ := by
  rw [Matrix.map_mul, Matrix.map_mul, cat4_map, ← proj_map, ← proj_map]
  rfl
end Functoriality

universe u
variable {L : Type u} [Field L] [CharZero L]

/-- A three-plane, given by its kernel equations, survives over a
characteristic-zero extension of L. -/
theorem grassmann_closed_three {F : Poly L 3} (h : F ∈ zcl L (exactLocus L 3 3 false)) :
    ∃ (k : Type u) (_ : Field k) (_ : CharZero k) (φ : L →+* k)
      (B : Matrix (Cell 3) (Cell 3) k), finrank k B.mulVecLin.ker = 3 ∧
        (cat3 (MvPolynomial.map φ F) * (proj B)ᵀ).rank ≤ 6 := by
  obtain ⟨E, instE, O, φ, T, P, he, hr⟩ := lift_closure h
  obtain ⟨B, hB, hd⟩ := integral_projection O (by simp [Cell]) (T.L 0)
  refine ⟨ResidueField O, inferInstance, charZero_of_injective_ringHom φ.injective,
    φ, B.map (residue O), hd, ?_⟩
  have ht := rank_residue_le O (cat3 P * (proj B)ᵀ)
  rw [polarized3_map, polarized3_map, he, hr] at ht
  exact ht.trans (exact3_rank T _ hB)

/-- Both planes are specialized at the same valuation and over the same
residue field. No individual summand is required to have an integral limit. -/
theorem grassmann_closed_four {F : Poly L 4} (h : F ∈ zcl L (exactLocus L 4 7 false)) :
    ∃ (k : Type u) (_ : Field k) (_ : CharZero k) (φ : L →+* k)
      (A B : Matrix (Cell 4) (Cell 4) k),
      finrank k A.mulVecLin.ker = 4 ∧ finrank k B.mulVecLin.ker = 4 ∧
        (proj A * cat4 (MvPolynomial.map φ F) * (proj B)ᵀ).rank ≤ 30 := by
  obtain ⟨E, instE, O, φ, T, P, he, hr⟩ := lift_closure h
  obtain ⟨A, hA, ha⟩ := integral_projection O (by simp [Cell]) (T.L 0)
  obtain ⟨B, hB, hb⟩ := integral_projection O (by simp [Cell]) (T.L 1)
  refine ⟨ResidueField O, inferInstance, charZero_of_injective_ringHom φ.injective,
    φ, A.map (residue O), B.map (residue O), ha, hb, ?_⟩
  have ht := rank_residue_le O (proj A * cat4 P * (proj B)ᵀ)
  rw [polarized4_map, polarized4_map, he, hr] at ht
  exact ht.trans (exact4_rank T _ _ hA hB)

/-- The same transfers, stated directly in terms of planes and π. -/
theorem grassmann_three_plane {F : Poly L 3} (h : F ∈ zcl L (exactLocus L 3 3 false)) :
    ∃ (k : Type u) (_ : Field k) (_ : CharZero k) (φ : L →+* k)
      (U : Plane k 3), finrank k U = 3 ∧
        (cat3 (MvPolynomial.map φ F) * (pi₂ U)ᵀ).rank ≤ 6 := by
  obtain ⟨k,instK,instC,φ,B,hB,hr⟩ := grassmann_closed_three h
  refine ⟨k,instK,instC,φ,B.mulVecLin.ker,hB,?_⟩
  have he := cut_rank_eq (cat3 (MvPolynomial.map φ F))
    (A := (1 : Matrix (Fin 3) (Fin 3) k)) rfl (quotient_ker B.mulVecLin.ker).symm
  simp only [cut,Loci.slot_one,Matrix.one_mul] at he
  exact he.le.trans hr

theorem grassmann_four_planes {F : Poly L 4} (h : F ∈ zcl L (exactLocus L 4 7 false)) :
    ∃ (k : Type u) (_ : Field k) (_ : CharZero k) (φ : L →+* k)
      (U V : Plane k 4), finrank k U = 4 ∧ finrank k V = 4 ∧
        (pi₂ U * cat4 (MvPolynomial.map φ F) * (pi₂ V)ᵀ).rank ≤ 30 := by
  obtain ⟨k,instK,instC,φ,A,B,hA,hB,hr⟩ := grassmann_closed_four h
  refine ⟨k,instK,instC,φ,A.mulVecLin.ker,B.mulVecLin.ker,hA,hB,?_⟩
  exact (cut_rank_eq (cat4 (MvPolynomial.map φ F))
    (quotient_ker A.mulVecLin.ker).symm (quotient_ker B.mulVecLin.ker).symm).le.trans hr

end PermP4Grassmann
