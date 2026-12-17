module

public import PermP4Grassmann.Echelon
public import PermP4Grassmann.Basic

/-! General matrix version of the one- and two-sided incidence loci. -/
@[expose] public section
noncomputable section
namespace PermP4Grassmann
open Matrix Module

variable {ι κ α β : Type} [DecidableEq α] [DecidableEq β]

def slot (α : Type) [DecidableEq α] {R : Type*} [CommRing R] (A : Matrix ι ι R) :
    Matrix (ι × α) (ι × α) R :=
  Matrix.of fun x y => if x.2 = y.2 then A x.1 y.1 else 0

theorem slot_map {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (A : Matrix ι ι R) :
    (slot α A).map f = slot α (A.map f) := by
  ext x y
  simp [slot, apply_ite f]

variable [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

def cut {R : Type*} [CommRing R] (A : Matrix ι ι R) (B : Matrix κ κ R)
    (M : Matrix (ι × α) (κ × β) R) :=
  slot α A * M * (slot β B)ᵀ

theorem cut_map {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (A : Matrix ι ι R) (B : Matrix κ κ R) (M : Matrix (ι × α) (κ × β) R) :
    (cut A B M).map f = cut (A.map f) (B.map f) (M.map f) := by
  rw [cut, cut, Matrix.map_mul, Matrix.map_mul, ← slot_map, ← slot_map]
  rfl

def incidence (K : Type*) [Field K] (d e r : ℕ) : Set (Matrix (ι × α) (κ × β) K) :=
  {M | ∃ (A : Matrix ι ι K) (B : Matrix κ κ K), finrank K A.mulVecLin.ker = d ∧
      finrank K B.mulVecLin.ker = e ∧ (cut A B M).rank ≤ r}

end PermP4Grassmann
