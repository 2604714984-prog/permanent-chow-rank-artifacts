module

public import PermExit1.F3Adj
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Matrix Finset Polynomial

variable {K : Type*} [Field K] {m q : ℕ}

def pencil (M H : Matrix (Fin q) (Fin q) K) : Matrix (Fin q) (Fin q) K[X] :=
  (C : K →+* K[X]).mapMatrix M + (X : K[X]) • (C : K →+* K[X]).mapMatrix H

def missingRows {R : Type*} [CommRing R] (b : Fin q → Bool) (W : Matrix (Fin q) (Fin q) R) :=
  Matrix.of fun i j ↦ if b i then W i j else (1 : Matrix (Fin q) (Fin q) R) i j

theorem missingDet {r d : ℕ} (e : Fin q ≃ Fin r ⊕ Fin d)
    (M H V U : Matrix (Fin q) (Fin q) K) (hv : IsUnit V) (hu : IsUnit U)
    (hm : V * M * U = (fromBlocks 1 0 0 0).submatrix e e)
    (good : (missingRows (fun i ↦ (e i).isRight) (V*H*U)).det ≠ 0) :
    (pencil M H).det ≠ 0 ∧ (pencil M H).det.natTrailingDegree = d := by
  let b (i : Fin q) := (e i).isRight
  let W := V*H*U
  let A : Matrix (Fin q) (Fin q) K[X] :=
    Matrix.of fun i j ↦ if b i then C (W i j) else C ((1 : Matrix (Fin q) (Fin q) K) i j) +
      X*C (W i j)
  have h0 : A.det.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,← coe_evalRingHom, RingHom.map_det]
    have h : (evalRingHom 0).mapMatrix A = missingRows b W := by
      ext i j
      by_cases h : b i <;> simp [A, missingRows,RingHom.mapMatrix_apply,h]
    rwa [h]
  have ha : A.det ≠ 0 := fun h ↦ h0 (by rw [h,coeff_zero])
  let w (i : Fin r ⊕ Fin d) : K[X] := if i.isRight then X else 1
  have he : (C : K →+* K[X]).mapMatrix V * pencil M H * (C : K →+* K[X]).mapMatrix U =
      Matrix.of fun i j ↦ w (e i) * A i j := by
    rw [pencil,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,← map_mul,← map_mul,
      ← map_mul,← map_mul,hm,← diagonal_one,← diagonal_zero,fromBlocks_diagonal,
      submatrix_diagonal_equiv]
    ext i j : 1
    simp only [A,w,b,W,RingHom.mapMatrix_apply,Matrix.add_apply,Matrix.map_apply,Matrix.smul_apply,
      smul_eq_mul,of_apply,diagonal_apply,Function.comp_apply,Matrix.one_apply]
    have aux (t : Fin r ⊕ Fin d) : (∃ a, t = .inl a) ∨ (∃ a, t = .inr a) := by cases t <;> simp
    rcases aux (e i) with ⟨a,h⟩|⟨a,h⟩ <;> simp only [h] <;> by_cases hij : i = j <;> simp [hij]
  have hp : ∏ i, w (e i) = X ^ d := by
    rw [Equiv.prod_comp,Fintype.prod_sum_type]
    simp [w]
  have hd := congrArg Matrix.det he
  rw [det_mul,det_mul, ← RingHom.map_det,← RingHom.map_det,det_mul_column,hp] at hd
  have hne : (pencil M H).det ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_mul] at hd
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) ha hd.symm
  have hv' := C_ne_zero.mpr ((isUnit_iff_isUnit_det _).mp hv).ne_zero
  have hu' := C_ne_zero.mpr ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  have ht := congrArg natTrailingDegree hd
  rw [natTrailingDegree_mul (mul_ne_zero hv' hne) hu',natTrailingDegree_mul hv' hne,
    natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) ha,natTrailingDegree_X_pow,
    natTrailingDegree_eq_zero.mpr (.inr h0)] at ht
  exact ⟨hne,by simpa using ht⟩


def blockRow (f : Fin q → Fin m) {R : Type*} (A : Matrix (Fin m) (Fin q) R) :=
  A.submatrix f _root_.id

theorem testBlock (f : Fin q → Fin m) (hf : Function.Injective f)
    (M : Matrix (Fin q) (Fin q) K) :
    ∃ P : MvPolynomial (Fin m × Fin q) K, P ≠ 0 ∧
    ∀ x : Fin m × Fin q → K, MvPolynomial.eval x P ≠ 0 →
      let H := Matrix.of fun i j ↦ x (i,j)
      let a := (pencil M (blockRow f H)).det
      a ≠ 0 ∧ a.natTrailingDegree + M.rank = q := by
  obtain ⟨V,U,e,hv,hu,hm⟩ := M.exists_rank_normal_form
  let b := fun i ↦ (e i).isRight
  let c : K →+* MvPolynomial (Fin m × Fin q) K := MvPolynomial.C
  let Xs : Matrix (Fin m) (Fin q) (MvPolynomial (Fin m × Fin q) K) :=
    Matrix.of fun i j ↦ MvPolynomial.X (i,j)
  let P := (missingRows b (c.mapMatrix V * blockRow f Xs * c.mapMatrix U)).det
  let B (x : Fin m × Fin q → K) := blockRow f (Matrix.of fun i j ↦ x (i,j))
  have eval (x : Fin m × Fin q → K) :
      MvPolynomial.eval x P = (missingRows b (V * B x * U)).det := by
    let φ := MvPolynomial.eval x
    have hvu (Y : Matrix (Fin q) (Fin q) K) : φ.mapMatrix (c.mapMatrix Y) = Y := by
      ext i j
      simp [RingHom.mapMatrix_apply,c,φ]
    have hx : φ.mapMatrix (blockRow f Xs) = B x := by
      ext i j
      simp [RingHom.mapMatrix_apply,blockRow,Xs,B,φ]
    have hy (Y : Matrix (Fin q) (Fin q) (MvPolynomial (Fin m × Fin q) K)) :
        φ.mapMatrix (missingRows b Y) = missingRows b (φ.mapMatrix Y) := by
      ext i j
      by_cases h : b i <;> simp [missingRows,RingHom.mapMatrix_apply,h,Matrix.one_apply]
    unfold P
    rw [RingHom.map_det,hy,map_mul,map_mul,hvu,hx,hvu]
  refine ⟨P,?_,?_⟩
  · let T := V⁻¹ * U⁻¹
    let x : Fin m × Fin q → K := fun a ↦ Function.extend f (fun i ↦ T i a.2) 0 a.1
    have he : B x = T := by
      ext i j
      exact hf.extend_apply (fun i ↦ T i j) 0 i
    have ht : V * B x * U = 1 := by
      rw [he,show T = V⁻¹ * U⁻¹ from rfl,← mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hv),
        one_mul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu)]
    have h1 : missingRows b (1 : Matrix (Fin q) (Fin q) K) = 1 := by
      ext i j
      simp [missingRows]
    intro h
    have g := eval x
    rw [h,map_zero,ht,h1,det_one] at g
    exact zero_ne_one g
  · intro x h
    rw [eval] at h
    obtain ⟨hn,hd⟩ := missingDet e M (B x) V U hv hu hm h
    exact ⟨hn,(congrArg (· + M.rank) hd).trans ((Nat.sub_add_cancel M.rank_le_card_width).trans (Fintype.card_fin q))⟩


def rowEnum (A : Sub (Fin m) q) : Fin q ≃ ↥A.val :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe A.val).trans A.property)).symm

def subsetRows {K : Type*} (A : Sub (Fin m) q) (l : Matrix (Fin m) (Fin q) K) :=
  blockRow (fun i ↦ (rowEnum A i).val) l

/-- One perturbation works on all maximal minors, with no genericity condition on l. -/
theorem transverse [Infinite K] (l : Matrix (Fin m) (Fin q) K) :
    ∃ H : Matrix (Fin m) (Fin q) K, ∀ A : Sub (Fin m) q,
      let a := (pencil (subsetRows A l) (subsetRows A H)).det
      a ≠ 0 ∧ a.natTrailingDegree + (rows l A.val).rank = q := by
  have h (A : Sub (Fin m) q) := testBlock (fun i ↦ (rowEnum A i).val)
    (Subtype.val_injective.comp (rowEnum A).injective) (subsetRows A l)
  choose P hp hgood using h
  have hne : (∏ A, P A) ≠ 0 := prod_ne_zero_iff.mpr fun A _ ↦ hp A
  have hex : ∃ x, MvPolynomial.eval x (∏ A, P A) ≠ 0 := by
    by_contra! he
    exact hne (MvPolynomial.funext (by simp [he]))
  obtain ⟨x,hx⟩ := hex
  rw [map_prod] at hx
  refine ⟨Matrix.of fun i j ↦ x (i,j),fun A ↦ ?_⟩
  have hr : (subsetRows A l).rank = (rows l A.val).rank :=
    Matrix.rank_submatrix (rows l A.val) (rowEnum A) (Equiv.refl _)
  rw [← hr]
  exact hgood A x (prod_ne_zero_iff.mp hx A (mem_univ _))

end PermExit1.F3
