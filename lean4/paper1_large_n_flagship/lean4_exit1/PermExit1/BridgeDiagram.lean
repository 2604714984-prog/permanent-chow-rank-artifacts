module

public import PermExit1.BridgeField
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section
noncomputable section
namespace PermExit1.Bridge

/-- A finite coordinate pool shared by all vertices and edges. -/
inductive Role where
  | basis | read | projection | lift | filter | pivot | inverse | slot | weight

structure Block (d : ℕ) where
  role : Role
  rows : ℕ
  cols : ℕ
  index : Matrix (Fin rows) (Fin cols) (Fin d)

structure Layout where
  d : ℕ
  blocks : List (Block d)
  identities : List (MvPolynomial (Fin d) ℤ)
  nonzeros : List (MvPolynomial (Fin d) ℤ)

variable {F E : Type*} [Field F] [Field E] {D : Layout}

def value {d : ℕ} (x : Fin d → F) := MvPolynomial.eval₂ (Int.castRingHom F) x

def certified (D : Layout) (x : Fin D.d → F) : Prop :=
  (∀ p ∈ D.identities, value x p = 0) ∧ (∀ p ∈ D.nonzeros, value x p ≠ 0)

structure FiniteDiagram (F : Type*) [Field F] (D : Layout) where
  coeff : Fin D.d → F
  cert : certified D coeff

theorem value_map (σ : F →+* E) (x : Fin D.d → F) (p : MvPolynomial (Fin D.d) ℤ) :
    value (σ ∘ x) p = σ (value x p) := by
  unfold value
  rw [MvPolynomial.eval₂_comp_left]
  have e : σ.comp (Int.castRingHom F) = Int.castRingHom E := by ext; simp
  rw [e]

theorem certified_map (σ : F →+* E) (x : Fin D.d → F) :
    certified D (σ ∘ x) ↔ certified D x := by
  simp only [certified, ne_eq, value_map (D := D), map_eq_zero_iff σ σ.injective]

def baseChange (σ : F →+* E) (Δ : FiniteDiagram F D) : FiniteDiagram E D :=
  ⟨σ ∘ Δ.coeff, (certified_map σ _).mpr Δ.cert⟩

abbrev fieldOf (S : Finset F) := Subfield.closure (↑S : Set F)

/-- Reflect every polynomial test, even those not registered in the layout. -/
def sameTests (Δ : FiniteDiagram F D) (Γ : FiniteDiagram E D) :=
  ∀ p : MvPolynomial (Fin D.d) ℤ, value Δ.coeff p = 0 ↔ value Γ.coeff p = 0

theorem baseTests (σ : F →+* E) (Δ : FiniteDiagram F D) : sameTests Δ (baseChange σ Δ) := by
  intro p
  change _ ↔ value (σ ∘ Δ.coeff) p = 0
  rw [value_map (D := D), map_eq_zero_iff σ σ.injective]

theorem descentWitness (Δ : FiniteDiagram F D) :
    ∃ (S : Finset F) (Γ : FiniteDiagram (fieldOf S) D),
      baseChange (fieldOf S).subtype Γ = Δ ∧ sameTests Γ Δ := by
  classical
  let S := Finset.univ.image Δ.coeff
  let y : Fin D.d → fieldOf S := fun i ↦ ⟨Δ.coeff i,
    Subfield.subset_closure (show Δ.coeff i ∈ S from Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let Γ : FiniteDiagram (fieldOf S) D :=
    ⟨y,(certified_map (D := D) (fieldOf S).subtype y).mp Δ.cert⟩
  exact ⟨S, Γ, rfl, baseTests (fieldOf S).subtype Γ⟩

end PermExit1.Bridge
