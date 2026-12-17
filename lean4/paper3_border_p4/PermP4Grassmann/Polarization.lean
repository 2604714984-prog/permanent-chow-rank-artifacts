module

public import PermP4Grassmann.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-! Polarization in ordered coordinates. Each quadratic factor is represented by its
symmetric matrix of second derivatives, including the diagonal entries. -/
@[expose] public section
noncomputable section
namespace PermP4Grassmann
open Matrix MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The full cubic polarization with one cell on the left and two on the right. -/
def cat3 (P : Poly R 3) : Matrix (Cell 3) (Pair 3) R :=
  Matrix.of fun a y => constantCoeff (pderiv a (pderiv y.1 (pderiv y.2 P)))

/-- The middle quartic polarization with two ordered cells on each side. -/
def cat4 (P : Poly R 4) : Matrix (Pair 4) (Pair 4) R :=
  Matrix.of fun x y => constantCoeff (pderiv x.1 (pderiv x.2 (pderiv y.1 (pderiv y.2 P))))

/-- Apply the linear quotient in the first coordinate of a pair. -/
def proj (A : Matrix (Cell n) (Cell n) R) : Matrix (Pair n) (Pair n) R :=
  Matrix.of fun x y => if x.2 = y.2 then A x.1 y.1 else 0

theorem proj_apply_vec (A : Matrix (Cell n) (Cell n) R) (q : Pair n → R) (x : Pair n) :
    ((proj A).mulVec q) x = (A.mulVec (fun i => q (i,x.2))) x.1 := by
  simp [proj, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

namespace Polar

theorem deriv_linear (v : Cell n → R) (a : Cell n) :
    pderiv a (linear v) = C (v a) := by
  simp [linear, map_sum, Pi.single_apply, mul_ite]

/-- Ordered polarization of a quadratic product, retaining the multiplicity two on
the diagonal even when both linear forms agree. -/
def quad (u v : Cell n → R) (x : Pair n) : R := u x.1 * v x.2 + v x.1 * u x.2

theorem proj_quad (A : Matrix (Cell n) (Cell n) R) (u v : Cell n → R)
    (hu : A.mulVec u = 0) (hv : A.mulVec v = 0) :
    (proj A).mulVec (quad u v) = 0 := by
  funext x
  rw [proj_apply_vec]
  have h : (fun i => quad u v (i,x.2)) = v x.2 • u + u x.2 • v := by
    funext i
    simp [quad, mul_comm]
  rw [h, mulVec_add, mulVec_smul, mulVec_smul, hu, hv, smul_zero, smul_zero, zero_add]
  rfl

def omit3 : Fin 3 → Fin 3 × Fin 3 := ![(1,2),(0,2),(0,1)]

def left4 : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def right4 : Fin 6 → Fin 4 × Fin 4 := ![(2,3),(1,3),(1,2),(0,3),(0,2),(0,1)]

def piece (p : Parent R n) (b : Fin n × Fin n) : Pair n → R :=
  quad (p b.1) (p b.2)

theorem cat3_term (c : R) (p : Parent R 3) :
    cat3 (C c * term p) = ∑ i, vecMulVec (c • p i) (piece p (omit3 i)) := by
  ext x y
  simp only [cat3, of_apply, term, Fin.prod_univ_three, pderiv_mul, pderiv_C,
    deriv_linear, map_add, mul_zero, zero_mul, add_zero, zero_add, map_mul,
    constantCoeff_C, Matrix.sum_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  simp [Fin.sum_univ_three, piece, omit3, quad]
  ring

set_option maxHeartbeats 1000000 in
theorem cat4_term (c : R) (p : Parent R 4) :
    cat4 (C c * term p) = ∑ i, vecMulVec (c • piece p (left4 i)) (piece p (right4 i)) := by
  ext x y
  simp only [cat4, of_apply, term, Fin.prod_univ_four, pderiv_mul, pderiv_C,
    deriv_linear, map_add, mul_zero, zero_mul, add_zero, zero_add, map_mul,
    constantCoeff_C, Matrix.sum_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  simp [Fin.sum_univ_six, piece, left4, right4, quad]
  ring

theorem cat3_sum {ι : Type*} [Fintype ι] (f : ι → Poly R 3) :
    cat3 (∑ i, f i) = ∑ i, cat3 (f i) := by
  ext a y
  simp only [cat3, of_apply, map_sum, Matrix.sum_apply]

theorem cat4_sum {ι : Type*} [Fintype ι] (f : ι → Poly R 4) :
    cat4 (∑ i, f i) = ∑ i, cat4 (f i) := by
  ext x y
  simp only [cat4, of_apply, map_sum, Matrix.sum_apply]

theorem kill3 (c : R) (p : Parent R 3) (B : Matrix (Cell 3) (Cell 3) R)
    (hB : ∀ j, B.mulVec (p j) = 0) :
    cat3 (C c * term p) * (proj B)ᵀ = 0 := by
  simp only [cat3_term, Matrix.sum_mul, vecMulVec_mul, vecMul_transpose, piece,
    proj_quad B _ _ (hB _) (hB _), vecMulVec_zero, Finset.sum_const_zero]

theorem kill4_left (c : R) (p : Parent R 4) (A : Matrix (Cell 4) (Cell 4) R)
    (hA : ∀ j, A.mulVec (p j) = 0) :
    proj A * cat4 (C c * term p) = 0 := by
  simp only [cat4_term, Matrix.mul_sum, mul_vecMulVec, mulVec_smul, piece,
    proj_quad A _ _ (hA _) (hA _), smul_zero, zero_vecMulVec, Finset.sum_const_zero]

theorem kill4_right (c : R) (p : Parent R 4) (B : Matrix (Cell 4) (Cell 4) R)
    (hB : ∀ j, B.mulVec (p j) = 0) :
    cat4 (C c * term p) * (proj B)ᵀ = 0 := by
  simp only [cat4_term, Matrix.sum_mul, vecMulVec_mul, vecMul_transpose, piece,
    proj_quad B _ _ (hB _) (hB _), vecMulVec_zero, Finset.sum_const_zero]

variable {K : Type*} [Field K]

/-- A sum of rank-one matrices factors through the space indexed by all the slots. -/
theorem rank_outer {α β : Type*} [Fintype β] {r d : ℕ}
    (L : Fin r → Fin d → α → K) (U : Fin r → Fin d → β → K) :
    (∑ i, ∑ j, vecMulVec (L i j) (U i j)).rank ≤ r * d := by
  let X : Matrix α (Fin r × Fin d) K := Matrix.of fun x ij => L ij.1 ij.2 x
  let Y : Matrix (Fin r × Fin d) β K := Matrix.of fun ij y => U ij.1 ij.2 y
  have h : ∑ i, ∑ j, vecMulVec (L i j) (U i j) = X * Y := by
    ext x y
    simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, X, Y, of_apply,
      Fintype.sum_prod_type]
  rw [h]
  simpa using (rank_mul_le_left X Y).trans X.rank_le_card_width

end Polar

open Polar
variable {K : Type*} [Field K]

theorem exact3_rank (T : Table K 3 3) (B : Matrix (Cell 3) (Cell 3) K)
    (hB : ∀ j, B.mulVec (T.L 0 j) = 0) :
    (cat3 (tableValue T) * (proj B)ᵀ).rank ≤ 6 := by
  rw [tableValue, cat3_sum, Fin.sum_univ_succ, Matrix.add_mul, kill3 _ _ B hB, zero_add]
  refine (rank_mul_le_left _ _).trans ?_
  simp only [cat3_term]
  exact rank_outer (r := 2) (d := 3) (fun i j => T.w i.succ • T.L i.succ j)
    (fun i j => piece (T.L i.succ) (omit3 j))

theorem exact4_rank (T : Table K 4 7) (A B : Matrix (Cell 4) (Cell 4) K)
    (hA : ∀ j, A.mulVec (T.L 0 j) = 0)
    (hB : ∀ j, B.mulVec (T.L 1 j) = 0) :
    (proj A * cat4 (tableValue T) * (proj B)ᵀ).rank ≤ 30 := by
  rw [tableValue, cat4_sum, Fin.sum_univ_succ, Matrix.mul_add, kill4_left _ _ A hA, zero_add,
    Matrix.mul_assoc, Fin.sum_univ_succ, Matrix.add_mul, show (0 : Fin 6).succ = 1 by rfl,
    kill4_right _ _ B hB, zero_add]
  refine (rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans ?_)
  simp only [cat4_term]
  exact rank_outer (r := 5) (d := 6)
    (fun i j => T.w i.succ.succ • piece (T.L i.succ.succ) (left4 j))
    (fun i j => piece (T.L i.succ.succ) (right4 j))

end PermP4Grassmann
