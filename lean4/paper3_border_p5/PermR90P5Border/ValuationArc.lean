module

public import PermR90P5Border.AllNBorderAndLifting
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! A valuative generic point for the actual polynomial-table locus.
The valuation need not be discrete. Only the total polynomial is integral. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open MvPolynomial Rank IsLocalRing Finset

section Dominating
variable {R F k : Type*} [CommRing R] [Field F] [Field k]

/-- Extend a specialization of a subring image to a place on the ambient field. -/
theorem dominate (f : R →+* F) (g : R →+* k)
    (h : RingHom.ker f ≤ RingHom.ker g) :
    ∃ (O : ValuationSubring F) (j : R →+* O), (∀ x, (j x : F) = f x) ∧
      ∀ x, g x = 0 → residue O (j x) = 0 := by
  let d : f.range →+* k := RingHom.liftOfSurjective f.rangeRestrict
    f.rangeRestrict_surjective ⟨g, by rw [RingHom.ker_rangeRestrict]; exact h⟩
  obtain ⟨O, hO, hm⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker d)
    (RingHom.ker_ne_top d)
  let j : R →+* O := f.codRestrict O.toSubring (fun x => hO ⟨x, rfl⟩)
  refine ⟨O, j, fun _ => rfl, fun x hx => ?_⟩
  have hd : f.rangeRestrict x ∈ RingHom.ker d := by
    rw [RingHom.mem_ker]
    exact (RingHom.liftOfSurjective_comp_apply _ _ _ x).trans hx
  have ho : (j x : F) ∈ (O.nonunits : Set F) := hm ⟨f.rangeRestrict x, hd, rfl⟩
  rw [← ValuationSubring.image_maximalIdeal] at ho
  obtain ⟨y, hy, he⟩ := ho
  exact (residue_eq_zero_iff _).mpr ((Subtype.ext he : y = j x) ▸ hy)

theorem integral_poly {σ : Type*} (O : ValuationSubring F) (P : MvPolynomial σ F)
    (h : ∀ i, P.coeff i ∈ O) :
    ∃ Q : MvPolynomial σ O, MvPolynomial.map O.subtype Q = P := by
  apply (mem_range_map_iff_coeffs_subset (f := O.subtype) (x := P)).mpr
  intro z hz
  obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp hz
  exact ⟨⟨_, h i⟩, rfl⟩

end Dominating

variable {K F : Type*} [Field K] [Field F] {n m : ℕ}

def readCoords (φ : K →+* F) (P : Poly F n) : MvPolynomial (Idx n) K →+* F :=
  eval₂Hom φ (fun i => P.coeff i)

theorem coords_test (p : MvPolynomial (Idx n) K) :
    Test (fun P : Poly K n => readCoords (RingHom.id K) P p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [readCoords, eval₂Hom_C, RingHom.id_apply]; exact Test.const c
  | add p q hp hq => simp only [map_add]; exact Test.add hp hq
  | mul_X p i hp =>
    simp only [map_mul, readCoords, eval₂Hom_X']
    exact Test.mul hp (Test.coord (MvPolynomial.lcoeff K i))

theorem specialize_poly (φ : K →+* F) (P : Poly F n) (p : Poly K n)
    (h : RingHom.ker (readCoords φ P) ≤ RingHom.ker (readCoords (RingHom.id K) p)) :
    ∃ (O : ValuationSubring F) (ι : K →+* O) (Q : MvPolynomial (Cell n) O),
      (∀ a, (ι a : F) = φ a) ∧ MvPolynomial.map O.subtype Q = P ∧
      MvPolynomial.map (residue O) Q = MvPolynomial.map ((residue O).comp ι) p := by
  obtain ⟨O, j, hj, hz⟩ := dominate _ _ h
  have he (i : Idx n) : (j (X i) : F) = P.coeff i := by
    rw [hj, readCoords, eval₂Hom_X']
  obtain ⟨Q, hQ⟩ := integral_poly O P (fun i => he i ▸ (j (X i)).property)
  refine ⟨O, j.comp C, Q, fun a => ?_, hQ, ?_⟩
  · rw [RingHom.comp_apply, hj, readCoords, eval₂Hom_C]
  · apply MvPolynomial.ext
    intro i
    have hi : Q.coeff i = j (X i) := by
      apply Subtype.ext
      exact ((coeff_map O.subtype Q i).symm.trans (congrArg (fun p : Poly F n => p.coeff i) hQ)).trans (he i).symm
    rw [coeff_map, coeff_map, hi, RingHom.comp_apply, RingHom.comp_apply]
    have hh := hz (X i - C (p.coeff i)) (by
      simp only [readCoords, map_sub, eval₂Hom_X', eval₂Hom_C, RingHom.id_apply, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at hh
    exact hh

abbrev Params (n m : ℕ) := Fin m × Option (Fin n × Cell n)
abbrev ParameterRing (K : Type*) [Field K] (n m : ℕ) := MvPolynomial (Params n m) K
abbrev GenericField (K : Type*) [Field K] (n m : ℕ) := FractionRing (ParameterRing K n m)

def family {R : Type*} [CommRing R] (u : Params n m → R) : MvPolynomial (Cell n) R :=
  ∑ i, C (u (i, none)) * ∏ j, ∑ g, C (u (i, some (j, g))) * X g

theorem map_family {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (u : Params n m → R) :
    MvPolynomial.map f (family u) = family (fun i => f (u i)) := by
  simp only [family, map_sum, map_mul, map_C, map_prod, map_X]

def paramTable (u : Params n m → K) : Table K n m :=
  ⟨fun i => u (i, none), fun i j g => u (i, some (j, g))⟩

theorem family_table (u : Params n m → K) :
    family u = tableValue (paramTable u) := by
  simp only [tableValue, PermR90P5Border.eval, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, term_apply, linear_apply, smul_eq_C_mul, family, paramTable]

def parameters (T : Table K n m) : Params n m → K
  | (i, none) => T.w i
  | (i, some (j, g)) => T.L i j g

theorem pad_table {r : ℕ} (h : r ≤ m) (T : Table K n r) :
    ∃ S : Table K n m, tableValue S = tableValue T := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨⟨Fin.append T.w (fun _ : Fin l => 0),
    Fin.append T.L (fun _ : Fin l => 0)⟩, ?_⟩
  simp only [tableValue, PermR90P5Border.eval, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right, zero_smul, sum_const_zero, add_zero]

theorem locus_rep {P : Poly K n} (h : P ∈ exactLocus K n m false) :
    ∃ u : Params n m → K, family u = P := by
  obtain ⟨r, hr, T, _, rfl⟩ := h
  obtain ⟨S, hS⟩ := pad_table hr T
  exact ⟨parameters S, (family_table _).trans hS⟩

def universal (K : Type*) [Field K] (n m : ℕ) : Table (GenericField K n m) n m :=
  paramTable (fun i => algebraMap (ParameterRing K n m) (GenericField K n m) (X i))

def ground (K : Type*) [Field K] (n m : ℕ) : K →+* GenericField K n m :=
  (algebraMap (ParameterRing K n m) (GenericField K n m)).comp C

theorem universal_relation (p : MvPolynomial (Idx n) K)
    (hp : readCoords (ground K n m) (tableValue (universal K n m)) p = 0)
    (u : Params n m → K) :
    readCoords (RingHom.id K) (family u) p = 0 := by
  let R := ParameterRing K n m
  let f : R →+* GenericField K n m := algebraMap R _
  let P : MvPolynomial (Cell n) R := family X
  let q : R := eval₂Hom C (fun i => P.coeff i) p
  have hq : q = 0 := by
    apply IsFractionRing.injective R (GenericField K n m)
    change f (eval₂Hom C (fun i => P.coeff i) p) = f 0
    rw [map_zero, map_eval₂Hom]
    have hP : MvPolynomial.map f P = tableValue (universal K n m) :=
      (map_family f X).trans (family_table _)
    simp_rw [← coeff_map, hP]
    exact hp
  have he := congrArg (MvPolynomial.eval u) hq
  change MvPolynomial.eval u (eval₂Hom C (fun i => P.coeff i) p) = MvPolynomial.eval u 0 at he
  rw [map_zero, map_eval₂Hom] at he
  have hu : MvPolynomial.map (MvPolynomial.eval u) P = family u := by
    simp only [P, map_family, eval_X]
  have hid : (MvPolynomial.eval u).comp C = RingHom.id K := by ext; simp
  simp_rw [← coeff_map, hu, hid] at he
  exact he

/-- This record fixes the *whole* integral sum. There is no restriction on poles
or on the rank of the residues of individual factors. -/
structure IntegralTable (T : Table F n m) (O : ValuationSubring F) where
  Q : MvPolynomial (Cell n) O
  generic : MvPolynomial.map O.subtype Q = tableValue T
  closed : MvPolynomial.map (residue O) Q = (target (ResidueField O) n).val

theorem border_valuation (hb : Border K n m) :
    ∃ (O : ValuationSubring (GenericField K n m)) (ι : K →+* O),
      (∀ a, (ι a : GenericField K n m) = ground K n m a) ∧
      Nonempty (IntegralTable (universal K n m) O) := by
  have h : RingHom.ker (readCoords (ground K n m) (tableValue (universal K n m))) ≤
      RingHom.ker (readCoords (RingHom.id K) (target K n).val) := by
    intro p hp
    apply hb _ (coords_test p)
    intro P hP
    obtain ⟨u, rfl⟩ := locus_rep hP
    exact universal_relation p hp u
  obtain ⟨O, ι, Q, hi, hg, hs⟩ := specialize_poly _ _ _ h
  exact ⟨O, ι, hi, ⟨⟨Q, hg, hs.trans (extend_target _ _)⟩⟩⟩

theorem field_charZero [CharZero K] (f : K →+* F) : CharZero F := by
  constructor
  intro a b hab
  apply Nat.cast_injective (R := K)
  apply f.injective
  simpa only [map_natCast] using hab

theorem residue_charZero [CharZero K] {O : ValuationSubring F} (ι : K →+* O) :
    CharZero (ResidueField O) :=
  field_charZero ((residue O).comp ι)

end PermR90P5Border.Bridge

