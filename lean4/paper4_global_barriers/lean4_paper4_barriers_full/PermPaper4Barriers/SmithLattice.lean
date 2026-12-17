module
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.Integer

open Module Finset IsLocalRing
noncomputable section
namespace PermPaper4Barriers.Smith
@[expose] public section

variable {ι κ R K : Type} [CommRing R] [Field K]

/-- Image of an integral lattice in the vector space after changing coefficients. -/
def fiber (φ : R →+* K) (U : Submodule R (ι → R)) : Submodule K (ι → K) :=
  Submodule.span K ((fun x => φ ∘ x) '' (U : Set (ι → R)))

theorem mem_fiber (φ : R →+* K) {U : Submodule R (ι → R)} {x : ι → R} (hx : x ∈ U) :
    φ ∘ x ∈ fiber φ U := Submodule.subset_span ⟨x,hx,rfl⟩

theorem change_projection [Fintype ι] (φ : R →+* K)
    (U : Submodule R (ι → R)) (P : Matrix κ ι R) :
    fiber φ (U.map P.mulVecLin) = (fiber φ U).map (P.map φ).mulVecLin := by
  unfold fiber
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨φ ∘ x,⟨x,hx,rfl⟩,funext fun i => (φ.map_mulVec P x i).symm⟩
  rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨P.mulVecLin x,⟨x,hx,rfl⟩,funext fun i => φ.map_mulVec P x i⟩

variable [Fintype ι]

/-- Extend a coordinate functional along any coefficient homomorphism. -/
def liftRow (φ : R →+* K) (f : Dual R (ι → R)) : Dual K (ι → K) :=
  ∑ j, φ (f (Pi.basisFun R ι j)) • LinearMap.proj j

theorem liftRow_eval (φ : R →+* K) (f : Dual R (ι → R)) (x : ι → R) :
    liftRow φ f (φ ∘ x) = φ (f x) := by
  have he : ∑ j, x j • Pi.basisFun R ι j = x := by
    simpa using (Pi.basisFun R ι).sum_repr x
  conv => rhs; rw [← he]
  simp [liftRow,LinearMap.sum_apply,mul_comm]

theorem basis_independent (φ : R →+* K) (b : Basis ι R (ι → R)) :
    LinearIndependent K (fun i => φ ∘ b i) := by
  classical
  apply LinearIndependent.of_pairwise_dual_eq_zero_one _ (fun i => liftRow φ (b.coord i))
  · intro i j hij
    simp [liftRow_eval,Basis.coord_apply,Ne.symm hij]
  intro i
  simp [liftRow_eval,Basis.coord_apply]

variable {U : Submodule R (ι → R)} {n : ℕ} (s : Basis.SmithNormalForm U ι n)

omit [Fintype ι] in
theorem diag_ne [Nontrivial R] (i : Fin n) : s.a i ≠ 0 := by
  intro he
  apply s.bN.ne_zero i
  exact Subtype.ext (by rw [s.snf,he,zero_smul]; rfl)

omit [Fintype ι] in
theorem fiber_diagonal (φ : R →+* K) :
    fiber φ U = Submodule.span K
      (Set.range (fun i : {i // φ (s.a i) ≠ 0} => φ ∘ s.bM (s.f i))) := by
  let W := Submodule.span K
      (Set.range (fun i : {i // φ (s.a i) ≠ 0} => φ ∘ s.bM (s.f i)))
  have he (i : Fin n) : φ ∘ (s.bN i : ι → R) = φ (s.a i) • (φ ∘ s.bM (s.f i)) := by
    rw [s.snf]
    funext j
    simp
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨c,rfl⟩ := s.bN.mem_submodule_iff.mp hx
    have hm (i : Fin n) : φ ∘ (s.bN i : ι → R) ∈ W := by
      rw [he]
      by_cases hi : φ (s.a i) = 0
      · rw [hi,zero_smul]; exact W.zero_mem
      exact W.smul_mem _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    have hsum : φ ∘ c.sum (fun i t => t • (s.bN i : ι → R)) =
        ∑ i ∈ c.support, φ (c i) • (φ ∘ (s.bN i : ι → R)) := by
      funext j
      simp [Finsupp.sum]
    dsimp only
    rw [hsum]
    exact W.sum_mem fun i _ => W.smul_mem _ (hm i)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply ((fiber φ U).smul_mem_iff i.property).mp
  rw [← he]
  exact mem_fiber φ (s.bN i).property

theorem fiber_rank (φ : R →+* K) :
    finrank K (fiber φ U) = Nat.card {i // φ (s.a i) ≠ 0} := by
  classical
  rw [fiber_diagonal s φ,Nat.card_eq_fintype_card]
  apply finrank_span_eq_card
  exact (basis_independent φ s.bM).comp
    (fun i : {i // φ (s.a i) ≠ 0} => s.f i) (s.f.injective.comp Subtype.val_injective)

/-- The number of nonzero nonunit elementary divisors. The normal form is on
the image lattice in the quotient, so it has no zero diagonal entries. -/
def nonunits : ℕ := Nat.card {i // ¬ IsUnit (s.a i)}

variable [IsDomain R]

include s in

theorem generic_rank (L : Type) [Field L] [Algebra R L] [IsFractionRing R L] :
    finrank L (fiber (algebraMap R L) U) = n := by
  rw [fiber_rank s]
  simp [diag_ne s]

omit [IsDomain R] in
theorem residue_rank [IsLocalRing R] :
    finrank (ResidueField R) (fiber (residue R) U) + nonunits s = n := by
  classical
  rw [fiber_rank s]
  simp only [residue_ne_zero_iff_isUnit,nonunits,Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl, Nat.add_sub_of_le (Fintype.card_subtype_le _), Fintype.card_fin]

variable {L : Type} [Field L] [Algebra R L] [IsFractionRing R L]

/-- The intersection of a generic subspace with the integral coordinate lattice. -/
def lattice (R : Type) [CommRing R] [Algebra R L] (V : Submodule L (ι → L)) :
    Submodule R (ι → R) where
  carrier := {x | algebraMap R L ∘ x ∈ V}
  zero_mem' := by
    change algebraMap R L ∘ (0 : ι → R) ∈ V
    rw [show algebraMap R L ∘ (0 : ι → R) = 0 by funext; simp]
    exact V.zero_mem
  add_mem' {x y} hx hy := by
    change algebraMap R L ∘ (x+y) ∈ V
    convert V.add_mem hx hy using 1
    funext i
    simp
  smul_mem' r x hx := by
    change algebraMap R L ∘ (r • x) ∈ V
    convert V.smul_mem (algebraMap R L r) hx using 1
    funext i
    simp

theorem recover (R : Type) [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (V : Submodule L (ι → L)) : fiber (algebraMap R L) (lattice R V) = V := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  intro y hy
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) y
  choose x hx using hb
  have hb0 : algebraMap R L b.val ≠ 0 := by
    exact (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  have he : algebraMap R L ∘ x = algebraMap R L b.val • y := by
    funext i
    exact (hx i).trans (Algebra.smul_def _ _)
  apply ((fiber (algebraMap R L) (lattice R V)).smul_mem_iff hb0).mp
  rw [← he]
  apply mem_fiber
  change algebraMap R L ∘ x ∈ V
  rw [he]
  exact V.smul_mem _ hy

omit [Fintype ι] [IsDomain R] in
theorem saturated (V : Submodule L (ι → L)) (x : ι → R) {a : R} (ha : a ≠ 0)
    (hx : a • x ∈ lattice R V) : x ∈ lattice R V := by
  change algebraMap R L ∘ x ∈ V
  apply (V.smul_mem_iff ((map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr ha)).mp
  convert (show algebraMap R L ∘ (a • x) ∈ V from hx) using 1
  funext i
  simp

omit [Fintype ι] in
theorem saturated_units (V : Submodule L (ι → L))
    (t : Basis.SmithNormalForm (lattice R V) ι n) (i : Fin n) : IsUnit (t.a i) := by
  have h : t.a i • t.bM (t.f i) ∈ lattice R V := by
    rw [← t.snf]
    exact (t.bN i).property
  let m : lattice R V := ⟨_,saturated V _ (diag_ne t i) h⟩
  have he := t.repr_apply_embedding_eq_repr_smul m (i := i)
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul] at he
  change t.bM.repr (t.bM (t.f i)) (t.f i) = _ at he
  rw [Basis.repr_self,Finsupp.single_eq_same] at he
  exact isUnit_iff_exists_inv.mpr ⟨_,he.symm⟩

variable [IsLocalRing R]

/-- Actual batchwise Grassmann limit in physical monomial coordinates. -/
def flat (R : Type) [CommRing R] [IsLocalRing R] [Algebra R L] (V : Submodule L (ι → L)) :=
  fiber (residue R) (lattice R V)

omit [Fintype ι] [IsDomain R] [IsFractionRing R L] in
theorem flat_mem (V : Submodule L (ι → L)) (y : ι → ResidueField R) :
    y ∈ flat R V ↔ ∃ x ∈ lattice R V, residue R ∘ x = y := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold flat fiber at h
    induction h using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨0,Submodule.zero_mem _,by funext; simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨x,hx,rfl⟩ := hu
      obtain ⟨y,hy,rfl⟩ := hv
      exact ⟨x+y,Submodule.add_mem _ hx hy,by funext; simp⟩
    | smul t u _ hu =>
      obtain ⟨x,hx,rfl⟩ := hu
      obtain ⟨a,rfl⟩ := residue_surjective t
      exact ⟨a • x,Submodule.smul_mem _ _ hx,by funext; simp⟩
  rintro ⟨x,hx,rfl⟩
  exact mem_fiber _ hx

variable [IsPrincipalIdealRing R]

def smith (U : Submodule R (ι → R)) := U.smithNormalForm (Pi.basisFun R ι)

theorem flat_rank (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsPrincipalIdealRing R] [Algebra R L] [IsFractionRing R L] (V : Submodule L (ι → L)) :
    finrank (ResidueField R) (flat R V) = finrank L V := by
  let t := (smith (lattice R V)).2
  have hg := generic_rank t L
  rw [recover] at hg
  have hr := residue_rank t
  have hu : nonunits t = 0 := by
    simp [nonunits, saturated_units V t]
  rw [hu,add_zero] at hr
  exact hr.trans hg.symm

end
end PermPaper4Barriers.Smith
