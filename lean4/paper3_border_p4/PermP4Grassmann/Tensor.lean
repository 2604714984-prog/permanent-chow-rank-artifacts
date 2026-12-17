module

public import PermP4Grassmann.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators

/-!
Column-separated forms and tensors in coordinates. The embedding has an
explicit linear left inverse given by simultaneous evaluation at standard
basis vectors, one for each column. This also transports the full space
of polynomial tests in either direction.
-/
@[expose] public section
noncomputable section
namespace PermP4Grassmann
open Finset MvPolynomial

/-- Coefficients of a tensor in the product of the standard bases. -/
abbrev TensorSpace (K : Type*) (n : ℕ) := (Fin n → Fin n) → K

variable {K : Type*} [Field K] {n m : ℕ}

/-- A pure tensor in coordinates, with a vector for each column. -/
def pureTensor (u : Fin n → Fin n → K) : TensorSpace K n :=
  fun a => ∏ j, u j (a j)

/-- Sum of standard basis tensors indexed by permutations. -/
def permanentTensor (K : Type*) [Field K] (n : ℕ) : TensorSpace K n :=
  ∑ σ : Equiv.Perm (Fin n), Pi.single (σ : Fin n → Fin n) 1

/-- The linear embedding Θ of tensors as column-transversal forms. -/
def theta (K : Type*) [Field K] (n : ℕ) : TensorSpace K n →ₗ[K] Poly K n where
  toFun t := ∑ a, C (t a) * ∏ j, X (a j, j)
  map_add' t s := by simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
  map_smul' c t := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, RingHom.id_apply,
      MvPolynomial.smul_eq_C_mul, mul_sum]

/-- Read off a tensor coordinate by evaluating one variable per column at
one and all the other variables at zero. -/
def readTensor (K : Type*) [Field K] (n : ℕ) : Poly K n →ₗ[K] TensorSpace K n where
  toFun P a := MvPolynomial.eval (fun g : Cell n => if g.1 = a g.2 then 1 else 0) P
  map_add' P Q := by funext a; simp
  map_smul' c P := by funext a; simp [MvPolynomial.smul_eq_C_mul]

theorem readTensor_theta (t : TensorSpace K n) :
    readTensor K n (theta K n t) = t := by
  funext a
  simp only [readTensor, theta, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, eval_C,
    map_prod, eval_X, Fintype.prod_boole, ← funext_iff, mul_ite, mul_one, mul_zero]
  simp

theorem theta_injective (K : Type*) [Field K] (n : ℕ) :
    Function.Injective (theta K n) :=
  Function.LeftInverse.injective (readTensor_theta (K := K) (n := n))

theorem theta_pure (u : Fin n → Fin n → K) :
    theta K n (pureTensor u) = ∏ j, ∑ i, C (u j i) * X (i,j) := by
  rw [Fintype.prod_sum]
  simp only [theta, pureTensor, LinearMap.coe_mk, AddHom.coe_mk, map_prod, prod_mul_distrib]

theorem theta_basis (K : Type*) [Field K] (a : Fin n → Fin n) :
    theta K n (Pi.single a 1) = ∏ j, X (a j,j) := by
  simp [theta, Pi.single_apply, apply_ite C, ite_mul]

theorem theta_permanent (K : Type*) [Field K] (n : ℕ) :
    theta K n (permanentTensor K n) = target K n := by
  simp only [permanentTensor, map_sum, theta_basis, target]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ ?_
  intro σ
  simp only [Equiv.inv_apply]
  convert (Equiv.prod_comp σ (fun i => (X (i, σ.symm i) : Poly K n))) using 1
  simp

/-- Tensor rank at most m, allowing fewer summands and arbitrary vectors.
There are no scalar weights in this definition. -/
def tensorLocus (K : Type*) [Field K] (n m : ℕ) : Set (TensorSpace K n) :=
  {t | ∃ r ≤ m, ∃ u : Fin r → Fin n → Fin n → K, ∑ i, pureTensor (u i) = t}

def TensorOrdinary (K : Type*) [Field K] (n m : ℕ) : Prop :=
  permanentTensor K n ∈ tensorLocus K n m

def TensorBorder (K : Type*) [Field K] (n m : ℕ) : Prop :=
  permanentTensor K n ∈ zcl K (tensorLocus K n m)

namespace TensorSpace

def parent (u : Fin n → Fin n → K) : Parent K n :=
  fun j g => if g.2 = j then u j g.1 else 0

theorem theta_term (u : Fin n → Fin n → K) :
    theta K n (pureTensor u) = term (parent u) := by
  rw [theta_pure, term]
  apply prod_congr rfl
  intro j _
  simp [linear, parent, Fintype.sum_prod_type, apply_ite C, ite_mul]

theorem scale_one_slot (q : Fin n) (c : K) (u : Fin n → Fin n → K) :
    pureTensor (fun j i => (if j = q then c else 1) * u j i) = c • pureTensor u := by
  funext a
  simp only [pureTensor, prod_mul_distrib, Pi.smul_apply, smul_eq_mul]
  simp

theorem embedded_locus (hn : 0 < n) :
    theta K n '' tensorLocus K n m = exactLocus K n m true := by
  ext P
  constructor
  · rintro ⟨_, ⟨r, hr, u, rfl⟩, rfl⟩
    let T : Table K n r := ⟨fun _ => 1, fun i => parent (u i)⟩
    refine ⟨r, hr, T, ?_, ?_⟩
    · intro _ i j g hg
      simp [T, parent, hg]
    · simp only [T, tableValue, map_one, one_mul, map_sum, theta_term]
  · rintro ⟨r, hr, T, hT, rfl⟩
    let q : Fin n := ⟨0, hn⟩
    let u : Fin r → Fin n → Fin n → K := fun s j i => T.L s j (i,j)
    have hu (s : Fin r) : parent (u s) = T.L s := by
      funext j g
      by_cases hg : g.2 = j
      · subst j
        simp [parent, u]
      · simp [parent, hg, hT rfl s j g hg]
    let v : Fin r → Fin n → Fin n → K :=
      fun s j i => (if j = q then T.w s else 1) * u s j i
    refine ⟨_, ⟨r, hr, v, rfl⟩, ?_⟩
    rw [map_sum, tableValue]
    apply sum_congr rfl
    intro s _
    rw [show pureTensor (v s) = T.w s • pureTensor (u s) from scale_one_slot q _ _,
      map_smul, MvPolynomial.smul_eq_C_mul, theta_term, hu]

theorem linear_test {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (f : U →ₗ[K] V) {p : V → K} (h : Test p) : Test (fun x => p (f x)) := by
  induction h with
  | const c => exact Test.const c
  | coord l => exact Test.coord (l.comp f)
  | add _ _ h₁ h₂ => exact Test.add h₁ h₂
  | mul _ _ h₁ h₂ => exact Test.mul h₁ h₂

/-- The image of every closure is the closure of the image. The converse
uses coefficient tests annihilating the image of Θ and the linear retraction. -/
theorem theta_closed (S : Set (TensorSpace K n)) :
    theta K n '' zcl K S = zcl K (theta K n '' S) := by
  ext P
  constructor
  · rintro ⟨x, hx, rfl⟩ p hp hz
    exact hx _ (linear_test (theta K n) hp) fun y hy => hz _ ⟨y, hy, rfl⟩
  · intro h
    refine ⟨readTensor K n P, ?_, ?_⟩
    · intro p hp hz
      apply h _ (linear_test (readTensor K n) hp)
      rintro _ ⟨x, hx, rfl⟩
      rw [readTensor_theta]
      exact hz _ hx
    · apply MvPolynomial.ext
      intro d
      let D := (theta K n).comp (readTensor K n) - LinearMap.id
      have he : ((lcoeff K d).comp D) P = 0 := by
        apply h _ (Test.coord _)
        rintro _ ⟨x, _, rfl⟩
        simp [D, readTensor_theta]
      simpa [D, sub_eq_zero] using he

end TensorSpace

theorem columnOrdinary_iff_tensorOrdinary (hn : 0 < n) :
    ColumnOrdinary K n m ↔ TensorOrdinary K n m := by
  rw [ColumnOrdinary, TensorOrdinary, ← TensorSpace.embedded_locus hn,
    ← theta_permanent K n]
  simp [Set.mem_image, (theta_injective K n).eq_iff]

theorem columnBorder_iff_tensorBorder (hn : 0 < n) :
    ColumnBorder K n m ↔ TensorBorder K n m := by
  rw [ColumnBorder, TensorBorder, ← TensorSpace.embedded_locus hn,
    ← TensorSpace.theta_closed, ← theta_permanent K n]
  simp [Set.mem_image, (theta_injective K n).eq_iff]

end PermP4Grassmann
