module
public import PermPaper4Barriers.GradDivide
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases

open Matrix MvPolynomial Finset
noncomputable section
namespace PermPaper4Barriers.Grad.Sharp
@[expose] public section

abbrev Ternary (K : Type) := Fin 3 → K
abbrev Cell := Fin 3 × Fin 3

variable {K R : Type} [Field K] [CommRing R]

def basis (i : Fin 3) : Ternary K := Pi.single i 1

/-- Polarization of a cubic with two coordinate directions gives its Hessian entry. -/
def polar (F : Ternary K → R) (x y z : Ternary K) :=
  F (x + y + z) - F (x + y) - F (x + z) - F (y + z) + F x + F y + F z

def hessian (F : Ternary K → R) (x : Ternary K) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => polar F x (basis i) (basis j)

def hdet (F : Ternary K → R) (x : Ternary K) := (hessian F x).det

/-- With u = 1/2 and i = 1 or 2 this extracts the coefficient of x₀² xᵢ. -/
def read (u : R) (F : Ternary K → R) (i : Fin 3) :=
  u * (F (basis 0 + basis i) - F (basis 0 - basis i) - F (basis i) - F (basis i))

def minor (u : R) (F : Ternary K → R) :=
  read u F 1 * read u (hdet F) 2 - read u F 2 * read u (hdet F) 1

def product (A : Matrix (Fin 3) (Fin 3) K) (x : Ternary K) : K :=
  ∏ i, (A *ᵥ x) i

theorem polar_product (A : Matrix (Fin 3) (Fin 3) K) (x y z : Ternary K) :
    polar (product A) x y z =
      (A *ᵥ x) 0 * ((A *ᵥ y) 1 * (A *ᵥ z) 2 + (A *ᵥ y) 2 * (A *ᵥ z) 1) +
      (A *ᵥ x) 1 * ((A *ᵥ y) 0 * (A *ᵥ z) 2 + (A *ᵥ y) 2 * (A *ᵥ z) 0) +
      (A *ᵥ x) 2 * ((A *ᵥ y) 0 * (A *ᵥ z) 1 + (A *ᵥ y) 1 * (A *ᵥ z) 0) := by
  simp only [polar,product,Fin.prod_univ_three,mulVec_add,Pi.add_apply]
  ring

def xyzHessian (x : Ternary K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, x 2, x 1; x 2, 0, x 0; x 1, x 0, 0]

theorem hessian_product (A : Matrix (Fin 3) (Fin 3) K) (x : Ternary K) :
    hessian (product A) x = Aᵀ * xyzHessian (A *ᵥ x) * A := by
  ext i j
  have hv (i j : Fin 3) : (A *ᵥ basis i) j = A j i := by
    simp [basis,mulVec,dotProduct,Pi.single_apply]
  simp [hessian, polar_product, hv, Matrix.mul_apply, Fin.sum_univ_three, xyzHessian]
  ring

theorem hdet_product (A : Matrix (Fin 3) (Fin 3) K) :
    hdet (product A) = (fun x => 2 * A.det ^ 2 * product A x) := by
  funext x
  rw [hdet,hessian_product,det_mul,det_mul,det_transpose,det_fin_three (xyzHessian _)]
  simp [xyzHessian,product,Fin.prod_univ_three]
  ring

theorem minor_product (u : K) (A : Matrix (Fin 3) (Fin 3) K) :
    minor u (product A) = 0 := by
  rw [minor,hdet_product]
  unfold read
  ring

def specimen (x : Ternary K) := x 0 ^ 2 * x 1 + x 2 ^ 3

theorem hessian_specimen (x : Ternary K) :
    hessian specimen x = !![2 * x 1, 2 * x 0, 0; 2 * x 0, 0, 0; 0, 0, 6 * x 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hessian,polar,specimen,basis,Pi.single_apply] <;> ring

theorem hdet_specimen (x : Ternary K) : hdet specimen x = -24 * x 0 ^ 2 * x 2 := by
  rw [hdet,hessian_specimen,det_fin_three]
  simp
  ring

theorem minor_specimen [CharZero K] :
    minor (2⁻¹ : K) (specimen (K := K)) = -24 := by
  norm_num [minor,read,hdet_specimen,specimen,basis,Pi.single_apply]

/-- The diagonal and 3-cycle slice of the three-by-three matrix. -/
def slice (x : Ternary K) (ij : Cell) : K :=
  !![x 0,x 2,0; 0,x 0,x 2; x 2,0,x 1] ij.1 ij.2

def sliceEval (f : Forms Cell K 3) (x : Ternary K) := eval (slice x) f.val

def sliceMatrix (z : Fin 3 × Cell → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => eval (slice (basis j)) (linear (fun c => z (i,c)))

theorem split_slice (z : Fin 3 × Cell → K) :
    sliceEval (splitForm z) = product (sliceMatrix z) := by
  funext x
  change eval (slice x) (∏ j, linear (fun c => z (j,c))) = _
  rw [map_prod, product]
  apply prod_congr rfl
  intro j _
  simp [mulVec,dotProduct,sliceMatrix,linear,slice,Fintype.sum_prod_type,Fin.sum_univ_three,
    basis,Pi.single_apply]
  ring

def permanent (K : Type) [Field K] : Forms Cell K 3 :=
  ⟨∑ p : Equiv.Perm (Fin 3), ∏ i, X (i,p i), by
    rw [mem_homogeneousSubmodule]
    apply IsHomogeneous.sum
    intro p _
    simpa using IsHomogeneous.prod univ (fun i => (X (i,p i) : MvPolynomial Cell K))
      (fun _ => 1) (fun i _ => isHomogeneous_X K (i,p i))⟩

theorem perms_three :
    (univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

theorem permanent_slice : sliceEval (permanent K) = specimen := by
  funext x
  simp only [sliceEval,permanent,map_sum,perms_three]
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp [Fin.prod_univ_three,slice,Equiv.swap_apply_def,specimen]
  ring

end
end PermPaper4Barriers.Grad.Sharp
