module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.FieldTheory.IsAlgClosed.Classification

@[expose] public section
noncomputable section
namespace PermExit1.Bridge
open Cardinal

variable {K : Type*} [Field K] [CharZero K]

abbrev generated (T : Finset K) :=
  IntermediateField.adjoin ℚ (Set.range (Subtype.val : T → K))

theorem finiteBasis (S : Finset K) :
    ∃ T : Finset K, T ⊆ S ∧ AlgebraicIndependent ℚ (Subtype.val : T → K) ∧
      ∀ a ∈ S, IsAlgebraic (generated T) a := by
  obtain ⟨s, hs⟩ := (AlgebraicIndependent.matroid ℚ K).exists_isBasis (↑S) (by simp)
  obtain ⟨ha, h, hb⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hs
  have hf := S.finite_toSet.subset h
  refine ⟨hf.toFinset, by simpa using h, ?_, ?_⟩
  · change AlgebraicIndepOn ℚ id (↑hf.toFinset : Set K)
    rwa [Set.Finite.coe_toFinset]
  · have le : Algebra.adjoin ℚ s ≤ (generated hf.toFinset).toSubalgebra := by
      apply le_trans _ (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
      rw [Subtype.range_val, Set.Finite.coe_toFinset]
    exact fun a aS ↦ (hb a aS).tower_top_of_subalgebra_le le

theorem complexLarge : Uncountable ℂ := by
  rw [← not_countable_iff]
  intro h
  exact not_countable_iff.mpr (inferInstance : Uncountable ℝ)
    (Complex.ofReal_injective.countable)

theorem avoid (F : Subfield ℂ) [Countable F] : ∃ z : ℂ, ¬ IsAlgebraic F z := by
  let := complexLarge
  by_contra! h
  exact Set.not_countable_univ ((Algebraic.countable F ℂ).mono fun x _ ↦ h x)

theorem complexFamily (ι : Type*) [Fintype ι] :
    ∃ z : ι → ℂ, AlgebraicIndependent ℚ z := by
  let := complexLarge
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hs mk_le_aleph0 aleph0_lt_mk
  have : Infinite s := infinite_iff.mpr (by rw [← he]; exact aleph0_le_mk _)
  let e := (Fintype.equivFin ι).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding s))
  exact ⟨_, hs.1.comp e e.injective⟩

def generator {T : Finset K} (t : T) : generated T :=
  ⟨t.val, IntermediateField.subset_adjoin ℚ _ ⟨t,rfl⟩⟩

omit [CharZero K] in
theorem fractionAux {F : Type*} [Field F] [Algebra F K] [Algebra F ℂ] (T : Finset K) (h : AlgebraicIndependent F (Subtype.val : T → K))
    (z : T → ℂ) (hz : AlgebraicIndependent F z) :
    ∃ σ : IntermediateField.adjoin F (Set.range (Subtype.val : T → K)) →+* ℂ,
      ∀ t : T, σ ⟨t.val, IntermediateField.subset_adjoin F _ ⟨t,rfl⟩⟩ = z t := by
  refine ⟨((IntermediateField.adjoin F (Set.range z)).val.comp
    (hz.aevalEquivField.toAlgHom.comp h.reprField)).toRingHom, ?_⟩
  intro t
  let x := algebraMap (MvPolynomial T F) (FractionRing (MvPolynomial T F)) (MvPolynomial.X t)
  have he : h.aevalEquivField x = ⟨t.val, IntermediateField.subset_adjoin F _ ⟨t,rfl⟩⟩ := by
    apply Subtype.ext
    rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  change (hz.aevalEquivField (h.aevalEquivField.symm (⟨t.val, IntermediateField.subset_adjoin F _ ⟨t,rfl⟩⟩))).val = _
  rw [← he, AlgEquiv.symm_apply_apply,
    AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]

theorem fractionStep (T : Finset K) (h : AlgebraicIndependent ℚ (Subtype.val : T → K))
    (z : T → ℂ) (hz : AlgebraicIndependent ℚ z) :
    ∃ σ : generated T →+* ℂ, ∀ t : T, σ (generator t) = z t :=
  fractionAux T h z hz

omit [CharZero K] in
theorem algebraicSteps (F : Subfield K) (σ : F →+* ℂ) (s : Set K)
    (ha : ∀ a ∈ s, IsAlgebraic F a) :
    ∃ τ : IntermediateField.adjoin F s →+* ℂ,
      τ.comp (algebraMap F (IntermediateField.adjoin F s)) = σ := by
  let := σ.toAlgebra
  let := IntermediateField.isAlgebraic_adjoin (fun a h ↦ (ha a h).isIntegral)
  let f : IntermediateField.adjoin F s →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨f.toRingHom, RingHom.ext f.commutes⟩

omit [CharZero K] in
theorem algebraicStep (F : Subfield K) (σ : F →+* ℂ) (a : K) (ha : IsAlgebraic F a) :
    ∃ τ : IntermediateField.adjoin F {a} →+* ℂ,
      τ.comp (algebraMap F (IntermediateField.adjoin F {a})) = σ :=
  algebraicSteps F σ {a} (by simpa)

theorem embedFinite (S : Finset K) :
    ∃ σ : Subfield.closure (↑S : Set K) →+* ℂ, Function.Injective σ := by
  obtain ⟨T, _, h, ha⟩ := finiteBasis S
  obtain ⟨z, hz⟩ := complexFamily T
  obtain ⟨σ, _⟩ := fractionStep T h z hz
  obtain ⟨τ, _⟩ := algebraicSteps (generated T).toSubfield σ (↑S) ha
  have le : Subfield.closure (↑S : Set K) ≤
      (IntermediateField.adjoin (generated T).toSubfield (↑S : Set K)).toSubfield :=
    Subfield.closure_le.mpr (IntermediateField.subset_adjoin _ _)
  exact ⟨τ.comp (Subfield.inclusion le), RingHom.injective _⟩

end PermExit1.Bridge
