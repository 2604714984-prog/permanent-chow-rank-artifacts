module

public import PermP4Grassmann.Valuation
public import Mathlib.Data.Matrix.Basic

/-! Valuative lifting for an arbitrary family of matrices. The source ring of all
functions on the family carries both the matrix and any pointwise witnesses.
A prime avoiding polynomials nonzero at the limiting point provides one field
for all these functions. Only the distinguished matrix entries need be integral. -/

@[expose] public section
noncomputable section
open MvPolynomial IsLocalRing
namespace PermP4Grassmann
universe u
variable {K : Type u} [Field K] {μ ν : Type}

namespace Family

theorem entry_test (p : MvPolynomial (μ × ν) K) :
    Test (fun M : Matrix μ ν K => eval (fun a => M a.1 a.2) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (Test.const (U := Matrix μ ν K) c)
  | add p q hp hq => simpa only [map_add] using Test.add hp hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact Test.mul hp (Test.coord (Matrix.entryLinearMap K K i.1 i.2))

/-- Select a prime of R disjoint from the image of the complement of ker g. -/
theorem generic {A : Type*} [CommRing A] {R : Type u} [CommRing R]
    (f : A →+* R) (g : A →+* K) (h : RingHom.ker f ≤ RingHom.ker g) :
    ∃ (E : Type u) (_ : Field E) (w : R →+* E),
      RingHom.ker (w.comp f) ≤ RingHom.ker g := by
  have : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  obtain ⟨Q, _, hQ, hle⟩ := Ideal.exists_ideal_comap_le_prime (f := f)
    (RingHom.ker g) (⊥ : Ideal R) (by rw [← RingHom.ker_eq_comap_bot]; exact h)
  let E := FractionRing (R ⧸ Q)
  let i := algebraMap (R ⧸ Q) E
  refine ⟨E, inferInstance, i.comp (Ideal.Quotient.mk Q), ?_⟩
  intro p hp
  apply hle
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
  apply IsFractionRing.injective (R ⧸ Q) E
  rw [map_zero]
  exact RingHom.mem_ker.mp hp

end Family

/-- The matrix specializes at the chosen point and its generic entries come from
one homomorphism defined on all functions on the family. -/
theorem family_lift {S : Set (Matrix μ ν K)} {X : Matrix μ ν K} (h : X ∈ zcl K S) :
    ∃ (E : Type u) (_ : Field E) (O : ValuationSubring E)
      (φ : K →+* ResidueField O) (w : (↥S → K) →+* E) (P : Matrix μ ν O),
      P.map O.subtype = Matrix.of (fun i j => w (fun s : ↥S => s.val i j)) ∧
      P.map (residue O) = X.map φ := by
  let f : MvPolynomial (μ × ν) K →+* (↥S → K) :=
    RingHom.pi fun s => eval (fun a => s.val a.1 a.2)
  let x : μ × ν → K := fun a => X a.1 a.2
  have hk : RingHom.ker f ≤ RingHom.ker (eval x) := by
    intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    refine h _ (Family.entry_test p) ?_
    exact fun y hy => congrFun hp ⟨y,hy⟩
  obtain ⟨E, hE, w, hw⟩ := Family.generic f (eval x) hk
  obtain ⟨O, φ, t, ht, hres⟩ := Parametric.center (w.comp f) x hw
  refine ⟨E, hE, O, φ, w, Matrix.of (fun i j => t (i,j)), ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    rw [Matrix.map_apply, Matrix.of_apply, ht, RingHom.comp_apply, Matrix.of_apply]
    apply congrArg w
    funext s
    exact eval_X _
  · exact Matrix.ext fun i j => hres (i,j)

end PermP4Grassmann
