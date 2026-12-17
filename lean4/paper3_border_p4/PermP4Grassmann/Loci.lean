module

public import PermP4Grassmann.IncidenceClosed
public import PermP4Grassmann.ProjectedRank
public import PermP4Grassmann.Tensor

/-! Lemma 2 for arbitrary dimensions and thresholds in affine-cone form.
An ordered list of a derivatives is used for the left coordinate of C^(a,2).
We retain a singleton factor on this index to use the same matrix theorem
for a = 0 and for positive a. -/
@[expose] public section
noncomputable section
namespace PermP4Grassmann
open Module Matrix MvPolynomial LinearMap

variable {K : Type*} [Field K] {n a d r : ℕ}

abbrev Plane (K : Type*) [Field K] (n : ℕ) := Submodule K (Cell n → K)

theorem exists_quotient (U : Plane K n) :
    ∃ A : Matrix (Cell n) (Cell n) K, A.mulVecLin.ker = U := by
  let O : ValuationSubring K := ⊤
  obtain ⟨S,B,_,hB,hU,_⟩ := integral_echelon O U
  exact ⟨1 - B.map O.subtype, (hB.map O.subtype).ker_complement.trans hU⟩

def quotientMatrix (U : Plane K n) := (exists_quotient U).choose

theorem quotient_ker (U : Plane K n) : (quotientMatrix U).mulVecLin.ker = U :=
  (exists_quotient U).choose_spec

def pi₂ (U : Plane K n) := proj (quotientMatrix U)

theorem pi₂_kernel (U : Plane K n) (q : Quad K n) (h : ∀ x y, q (x,y) = q (y,x)) :
    (pi₂ U).mulVec q = 0 ↔ q ∈ SymSq U := by
  rw [pi₂, proj_zero_iff _ _ h, quotient_ker]

theorem target_three_plane (U : Plane K 3) (h : finrank K U = 3) :
    (cat3 (target K 3) * (pi₂ U)ᵀ).rank = 9 :=
  projected3_rank _ (by rw [quotient_ker,h])

theorem target_four_planes (U V : Plane K 4) (h : finrank K U = 4) (g : finrank K V = 4) :
    34 ≤ (pi₂ U * cat4 (target K 4) * (pi₂ V)ᵀ).rank :=
  projected4_rank _ _ (by rw [quotient_ker,h]) (by rw [quotient_ker,g])

namespace Loci

def read (l : List (Cell n)) : Poly K n →ₗ[K] K where
  toFun p := constantCoeff (FullDerivative.run l p)
  map_add' p q := by
    induction l generalizing p q with
    | nil => exact map_add _ p q
    | cons i l ih => rw [FullDerivative.run_cons, map_add, ih]; rfl
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_C_mul, smul_eq_mul]
    induction l generalizing p with
    | nil => simp [FullDerivative.run]
    | cons i l ih => rw [FullDerivative.run_cons, pderiv_C_mul, ih]; rfl

/-- Ordered polarization. Every row of a symmetric flattening occurs,
with repetitions for alternative orderings of the same derivatives. -/
def polar (K : Type*) [Field K] (n a : ℕ) :
    Poly K n →ₗ[K] Matrix (Unit × (Fin a → Cell n)) (Pair n) K where
  toFun p := Matrix.of fun x y => read (y.2 :: y.1 :: List.ofFn x.2) p
  map_add' p q := by ext i j; simp
  map_smul' c p := by ext i j; simp

def middle (K : Type*) [Field K] :
    Poly K 4 →ₗ[K] Matrix (Pair 4) (Pair 4) K where
  toFun := cat4
  map_add' p q := by ext i j; simp [cat4]
  map_smul' c p := by
    ext i j
    simp only [cat4, of_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_C_mul, pderiv_C_mul, map_mul, constantCoeff_C]

theorem slot_one {ι α : Type} [DecidableEq ι] [DecidableEq α] :
    slot α (1 : Matrix ι ι K) = 1 := by
  ext i j
  simp [slot,Matrix.one_apply, Prod.ext_iff, ← ite_and, and_comm]

theorem one_kernel {ι : Type} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι K).mulVecLin.ker = ⊥ := by
  rw [mulVecLin_one, ker_id]

/-- Single projection at b = 2. The degree is a+2. -/
def X₁ (K : Type*) [Field K] (a d r : ℕ) : Set (Poly K (a+2)) :=
  {F | ∃ U : Plane K (a+2), finrank K U = d ∧
    (polar K (a+2) a F * (pi₂ U)ᵀ).rank ≤ r}

/-- Bilateral projection at a = b = 2. -/
def X₂ (K : Type*) [Field K] (d r : ℕ) : Set (Poly K 4) :=
  {F | ∃ U V : Plane K 4, finrank K U = d ∧ finrank K V = d ∧
    (pi₂ U * cat4 F * (pi₂ V)ᵀ).rank ≤ r}

theorem single_preimage (K : Type*) [Field K] (a d r : ℕ) :
    X₁ K a d r = (polar K (a+2) a) ⁻¹' incidence K 0 d r := by
  ext F
  constructor
  · rintro ⟨U,hu,h⟩
    refine ⟨1, quotientMatrix U, by rw [one_kernel,finrank_bot], by rw [quotient_ker,hu], ?_⟩
    rw [cut,slot_one, Matrix.one_mul]
    exact h
  · rintro ⟨A,B,ha,hb,h⟩
    refine ⟨B.mulVecLin.ker,hb,?_⟩
    have e : A.mulVecLin.ker = (1 : Matrix Unit Unit K).mulVecLin.ker := by
      rw [one_kernel]
      exact Submodule.finrank_eq_zero.mp ha
    have eq := cut_rank_eq (polar K (a+2) a F) e (quotient_ker B.mulVecLin.ker).symm
    rw [cut,slot_one, Matrix.one_mul] at eq
    exact eq.le.trans h

theorem bilateral_preimage (K : Type*) [Field K] (d r : ℕ) :
    X₂ K d r = middle K ⁻¹' incidence K d d r := by
  ext F
  constructor
  · rintro ⟨U,V,hu,hv,h⟩
    exact ⟨quotientMatrix U, quotientMatrix V, by rw [quotient_ker,hu],
      by rw [quotient_ker,hv], h⟩
  · rintro ⟨A,B,ha,hb,h⟩
    refine ⟨A.mulVecLin.ker,B.mulVecLin.ker,ha,hb,?_⟩
    exact (cut_rank_eq (cat4 F) (quotient_ker A.mulVecLin.ker).symm
      (quotient_ker B.mulVecLin.ker).symm).le.trans h

theorem zcl_preimage {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (f : V →ₗ[K] W) {S : Set W} (hS : zcl K S = S) :
    zcl K (f ⁻¹' S) = f ⁻¹' S := by
  refine Set.Subset.antisymm ?_ (subset_closed _)
  intro x hx
  change f x ∈ S
  rw [← hS]
  exact fun p hp hv => hx _ (TensorSpace.linear_test f hp) (fun y hy => hv _ hy)

theorem single_closed (K : Type*) [Field K] [IsAlgClosed K] (a d r : ℕ) :
    zcl K (X₁ K a d r) = X₁ K a d r := by
  rw [single_preimage]
  exact zcl_preimage _ incidence_closed

theorem bilateral_closed (K : Type*) [Field K] [IsAlgClosed K] (d r : ℕ) :
    zcl K (X₂ K d r) = X₂ K d r := by
  rw [bilateral_preimage]
  exact zcl_preimage _ incidence_closed

end Loci
end PermP4Grassmann
