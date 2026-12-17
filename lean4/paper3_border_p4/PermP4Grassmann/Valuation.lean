module

public import PermP4Grassmann.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-! Lifting a point of the true Zariski closure to a generic decomposition.
Only the sum must be integral. The individual parameters can have poles. -/

open MvPolynomial IsLocalRing
@[expose] public section
noncomputable section
namespace PermP4Grassmann
namespace Parametric

/-- Center a field-valued tuple of coordinates over the specified residue point. -/
theorem center {K σ : Type*} [Field K] {E : Type*} [Field E]
    (f : MvPolynomial σ K →+* E) (x : σ → K)
    (h : RingHom.ker f ≤ RingHom.ker (eval x)) :
    ∃ (O : ValuationSubring E) (φ : K →+* ResidueField O) (t : σ → O),
      (∀ a, O.subtype (t a) = f (X a)) ∧ (∀ a, residue O (t a) = φ (x a)) := by
  have hk : RingHom.ker f.rangeRestrict ≤ RingHom.ker (eval x) := by
    rw [RingHom.ker_rangeRestrict]
    exact h
  have : (RingHom.ker (eval x)).IsPrime := RingHom.ker_isPrime _
  have hp := Ideal.map_isPrime_of_surjective f.rangeRestrict_surjective hk
  obtain ⟨O, hO, hm⟩ := Ideal.image_subset_nonunits_valuationSubring _ hp.ne_top
  let η : MvPolynomial σ K →+* O :=
    f.codRestrict O.toSubring (fun p => hO (f.mem_range_self p))
  refine ⟨O, (residue O).comp (η.comp C), fun a => η (X a), fun _ => rfl, ?_⟩
  intro a
  change residue O (η (X a)) = residue O (η (C (x a)))
  rw [← sub_eq_zero, ← map_sub, ← map_sub, residue_eq_zero_iff,
    ← ValuationSubring.coe_mem_nonunits_iff]
  have hz : X a - C (x a) ∈ RingHom.ker (eval x) := by simp [RingHom.mem_ker]
  exact hm ⟨_, Ideal.mem_map_of_mem f.rangeRestrict hz, rfl⟩

/-- The range of the coordinate homomorphism is the quotient by its kernel.
The prime induced by evaluation at F can be centered in a valuation subring
of the ambient field. Reducing the integral coefficients then recovers F. -/
theorem specialize {σ K E : Type*} [Field K] [Field E]
    (j : K →+* E) (G : MvPolynomial σ E) (F : MvPolynomial σ K)
    (h : RingHom.ker (eval₂Hom j G.coeff) ≤ RingHom.ker (eval F.coeff)) :
    ∃ (O : ValuationSubring E) (φ : K →+* ResidueField O) (P : MvPolynomial σ O),
      MvPolynomial.map O.subtype P = G ∧
      MvPolynomial.map (residue O) P = MvPolynomial.map φ F := by
  classical
  obtain ⟨O,φ,t,ht,hr⟩ := center (eval₂Hom j G.coeff) F.coeff h
  have hG : G ∈ Set.range (MvPolynomial.map O.subtype) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨t i, (ht i).trans (eval₂Hom_X' _ _ _)⟩
  obtain ⟨P, hP⟩ := hG
  refine ⟨O, φ, P, hP, ?_⟩
  apply MvPolynomial.ext
  intro i
  have he : P.coeff i = t i := by
    apply O.subtype_injective
    rw [← coeff_map, hP, ht]
    exact (eval₂Hom_X' _ _ _).symm
  rw [coeff_map, coeff_map, he, hr]

variable {K : Type*} [Field K] {n m : ℕ}

/-- A polynomial in the coefficient coordinates is a test in the ambient space. -/
theorem coeff_test (p : MvPolynomial (Cell n →₀ ℕ) K) :
    Test (fun G : Poly K n => eval G.coeff p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (Test.const (U := Poly K n) a)
  | add p q hp hq => simpa only [map_add] using Test.add hp hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact Test.mul hp (Test.coord (lcoeff K i))

theorem padded {F : Poly K n} (hF : F ∈ exactLocus K n m false) :
    ∃ T : Table K n m, tableValue T = F := by
  obtain ⟨r, hr, T, _, rfl⟩ := hF
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  refine ⟨⟨Fin.append T.w (0 : Fin t → K), Fin.append T.L (0 : Fin t → Parent K n)⟩, ?_⟩
  rw [tableValue, Fin.sum_univ_add]
  simp [tableValue, Fin.append_left, Fin.append_right]

abbrev Vars (n m : ℕ) := Fin m ⊕ (Fin m × Fin n × Cell n)

def universal (K : Type*) [Field K] (n m : ℕ) : Table (MvPolynomial (Vars n m) K) n m :=
  ⟨fun i => X (.inl i), fun i j g => X (.inr (i, j, g))⟩

def coordinates (T : Table K n m) : Vars n m → K :=
  Sum.elim T.w (fun x => T.L x.1 x.2.1 x.2.2)

theorem specialize_table (T : Table K n m) :
    MvPolynomial.map (eval (coordinates T)) (tableValue (universal K n m)) = tableValue T := by
  rw [← extend_value]
  simp only [extendTable, universal, eval_X, coordinates, Sum.elim_inl, Sum.elim_inr]

/-- The kernel condition is obtained from the actual polynomial parametrization,
using every coefficient, including coefficients absent from the generic support. -/
theorem kernel_le {F : Poly K n} (h : F ∈ zcl K (exactLocus K n m false)) :
    RingHom.ker (eval₂Hom C (tableValue (universal K n m)).coeff) ≤
      RingHom.ker (eval F.coeff) := by
  intro p hp
  rw [RingHom.mem_ker] at hp ⊢
  refine h _ (coeff_test p) ?_
  intro y hy
  obtain ⟨T, rfl⟩ := padded hy
  let e := eval (coordinates T)
  have hc : e.comp C = RingHom.id K := by ext a; simp [e]
  have he : (fun i => e ((tableValue (universal K n m)).coeff i)) =
      (fun i => (tableValue T).coeff i) := by
    funext i
    rw [← coeff_map, specialize_table]
  have hzero := congrArg e hp
  rw [map_eval₂Hom, hc, he, map_zero, coe_eval₂Hom, eval₂_id] at hzero
  exact hzero

end Parametric

universe u
variable {K : Type u} [Field K] {n m : ℕ}

/-- A specialization of a genuine m-term table over a field of rational functions.
The field map into the residue field preserves the characteristic. -/
theorem lift_closure {F : Poly K n} (h : F ∈ zcl K (exactLocus K n m false)) :
    ∃ (E : Type u) (_ : Field E) (O : ValuationSubring E)
      (φ : K →+* ResidueField O) (T : Table E n m) (P : Poly O n),
      MvPolynomial.map O.subtype P = tableValue T ∧
      MvPolynomial.map (residue O) P = MvPolynomial.map φ F := by
  let R := MvPolynomial (Parametric.Vars n m) K
  let E := FractionRing R
  let i := algebraMap R E
  let G := tableValue (Parametric.universal K n m)
  let T := extendTable i (Parametric.universal K n m)
  have hk : RingHom.ker (eval₂Hom (i.comp C) (tableValue T).coeff) ≤
      RingHom.ker (eval F.coeff) := by
    intro p hp
    apply Parametric.kernel_le h
    rw [RingHom.mem_ker] at hp ⊢
    apply IsFractionRing.injective R E
    change i _ = i 0
    have he : (fun k => i (G.coeff k)) = (fun k => (tableValue T).coeff k) := by
      funext k
      rw [← coeff_map, ← extend_value]
    change i (eval₂Hom C G.coeff p) = _
    rw [map_zero, map_eval₂Hom, he]
    exact hp
  obtain ⟨O, φ, P, hP, hF⟩ := Parametric.specialize _ _ _ hk
  exact ⟨E, inferInstance, O, φ, T, P, hP, hF⟩

end PermP4Grassmann
