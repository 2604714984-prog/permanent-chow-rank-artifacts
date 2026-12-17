module
public import PermPaper4Barriers.SmithPartials

noncomputable section
open Module Finset IsLocalRing
open scoped Classical
namespace PermPaper4Barriers.Smith
@[expose] public section

variable {n j : ℕ} {K : Type} [Field K]

/-- Intersection dimension with the true derivative space of the permanent. -/
def coverage (V : Submodule K (Mono n j → K)) : ℕ :=
  finrank K (V ⊓ derivativeSpace j (Band.permanent K n) : Submodule K (Mono n j → K))

def excess (V : Submodule K (Mono n j → K)) := z V - coverage V

theorem c_coverage (V : Submodule K (Mono n j → K)) :
    c ((minors n j).projection K) V = coverage V := by
  rw [c,coverage,Blocks.kernel,permanent_space]

theorem k_excess (V : Submodule K (Mono n j → K)) :
    k ((minors n j).projection K) V = excess V := by
  rw [k_eq,c_coverage]; rfl

/-- The integral quotient by the ordinary derivative module is free, with one
coordinate omitted for each subpermanent. -/
def integralQuotient (R : Type) [CommRing R] (n j : ℕ) :
    ((Mono n j → R) ⧸ derivativeSpace j (integralPermanent n R))
      ≃ₗ[R] ((minors n j).Tail → R) :=
  (Submodule.quotEquivOfEq _ _ (integral_space R n j)).trans
    ((minors n j).quotientEquiv R)

variable {R L α : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field L] [Algebra R L] [IsFractionRing R L]

/-- Exact differential spaces of arbitrary split products, allowing arbitrary
coefficients over the fraction field, repeated or dependent factors and zero terms. -/
def batch (j : ℕ) (F : α → Fin n × Cell n → L) (S : Finset α) :=
  ⨆ i ∈ S, derivativeSpace j (Grad.splitForm (F i)).val

@[simp] theorem batch_empty (j : ℕ) (F : α → Fin n × Cell n → L) :
    batch j F ∅ = ⊥ := by simp [batch]

def loss (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R L] (V : Submodule L (Mono n j → L)) :=
  tau ((minors n j).projection R) V

variable (R)

/-- Jump formulas for genuine intersections, with the equivalent additive
form of the k-formula included to rule out truncated-subtraction artifacts. -/
theorem physical_jump (V : Submodule L (Mono n j → L)) :
    z (flat R V) = z V ∧
    coverage (flat R V) = coverage V + loss R V ∧
    excess (flat R V) + loss R V = excess V ∧
    excess (flat R V) = excess V - loss R V := by
  have h := jump ((minors n j).projection R) V
  rw [Blocks.base_change,Blocks.base_change,c_coverage,c_coverage,k_excess,k_excess] at h
  exact ⟨h.1,h.2.1,h.2.2,Nat.eq_sub_of_add_eq h.2.2⟩

theorem batch_jump (j : ℕ) (F : α → Fin n × Cell n → L) (S : Finset α) :
    let V := batch j F S
    z (flat R V) = z V ∧
    coverage (flat R V) = coverage V + loss R V ∧
    excess (flat R V) + loss R V = excess V ∧
    excess (flat R V) = excess V - loss R V :=
  physical_jump R _

theorem batch_increments (j : ℕ) (F : α → Fin n × Cell n → L) (S T : Finset α) :
    let A := batch j F S
    let B := batch j F T
    diff z (flat R A) (flat R B) = diff z A B ∧
    diff coverage (flat R A) (flat R B) = diff coverage A B + diff (loss R) A B ∧
    diff excess (flat R A) (flat R B) = diff excess A B - diff (loss R) A B := by
  obtain ⟨ha,hc,hk,_⟩ := physical_jump R (batch j F S)
  obtain ⟨hb,hc',hk',_⟩ := physical_jump R (batch j F T)
  dsimp only [diff]
  omega

/-- Any sequence of batches starting at the empty one, including either
orientation of any ordering. No monotonicity of the Smith losses is required. -/
theorem batch_prefix_iff (j : ℕ) (F : α → Fin n × Cell n → L)
    (S : ℕ → Finset α) (h0 : S 0 = ∅) (m : ℕ) :
    let V := fun i => batch j F (S i)
    (∀ i < m,
      diff coverage (flat R (V i)) (flat R (V (i+1))) = diff coverage (V i) (V (i+1)) ∧
      diff excess (flat R (V i)) (flat R (V (i+1))) = diff excess (V i) (V (i+1))) ↔
    ∀ i ≤ m, loss R (V i) = 0 := by
  simpa only [Blocks.base_change,diff,c_coverage,k_excess,loss] using
    prefix_iff ((minors n j).projection R) (fun i => batch j F (S i))
      (by rw [h0,batch_empty]) m

section Source

variable {ι κ : Type} [Fintype ι] {m : ℕ} {R L : Type} [CommRing R]
  [IsDomain R] [IsDiscreteValuationRing R] [Field L] [Algebra R L]

/-- The actual restriction onto its projected image lattice. -/
def ontoImage (P : Matrix κ ι R) (V : Submodule L (ι → L)) :
    lattice R V →ₗ[R] projected P V :=
  (P.mulVecLin.domRestrict (lattice R V)).codRestrict _ fun x => ⟨x,x.property,rfl⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem image_surjective (P : Matrix κ ι R) (V : Submodule L (ι → L)) :
    Function.Surjective (ontoImage P V) := by
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem source_split {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [Free R Y] (f : X →ₗ[R] Y) (hf : Function.Surjective f) :
    ∃ u : X ≃ₗ[R] Y × LinearMap.ker f, ∀ x, (u x).1 = f x := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hr (y : Y) : f (g y) = y := DFunLike.congr_fun hg y
  let u : X →ₗ[R] Y × LinearMap.ker f := f.prod
    ((LinearMap.id - g.comp f).codRestrict _ (fun x => by
      rw [LinearMap.mem_ker]; simp [hr]))
  have hu : Function.Bijective u := by
    constructor
    · intro x y h
      have h1 : f x = f y := congrArg Prod.fst h
      have h2 : x - g (f x) = y - g (f y) := congrArg (fun z => z.2.val) h
      rw [h1] at h2
      exact sub_left_injective h2
    rintro ⟨y,k⟩
    refine ⟨g y + k.val,Prod.ext ?_ (Subtype.ext ?_)⟩
    · change f (g y + k.val) = y
      rw [map_add,hr,LinearMap.mem_ker.mp k.property,add_zero]
    change g y + k.val - g (f (g y + k.val)) = k.val
    rw [map_add,hr,LinearMap.mem_ker.mp k.property,add_zero,add_sub_cancel_left]
  exact ⟨LinearEquiv.ofBijective u hu,fun x => rfl⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- Pull back the PID image basis to the source and split off the entire zero block.
The displayed sum is the actual projection on every integral source vector. -/
theorem source_diagonal (P : Matrix κ ι R) (V : Submodule L (ι → L))
    (s : Basis.SmithNormalForm (projected P V) κ m) :
    ∃ u : lattice R V ≃ₗ[R] (Fin m → R) × LinearMap.ker (ontoImage P V),
      ∀ x : lattice R V, P.mulVecLin x.val =
        ∑ i, ((u x).1 i * s.a i) • s.bM (s.f i) := by
  let _ := Free.of_basis s.bN
  obtain ⟨v,hv⟩ := source_split (ontoImage P V) (image_surjective P V)
  refine ⟨v.trans (LinearEquiv.prodCongr s.bN.equivFun (LinearEquiv.refl R _)),?_⟩
  intro x
  change ((ontoImage P V x : projected P V) : κ → R) =
    ∑ i, (s.bN.repr (v x).1 i * s.a i) • s.bM (s.f i)
  rw [hv]
  have he := congrArg (projected P V).subtype (s.bN.sum_repr (ontoImage P V x))
  rw [map_sum] at he
  simpa only [map_smul,Submodule.subtype_apply,s.snf,mul_smul] using he.symm

theorem diagonal_powers {U : Submodule R (κ → R)} (s : Basis.SmithNormalForm U κ m)
    {t : R} (ht : Ideal.span {t} = maximalIdeal R) :
    ∃ e : Fin m → ℕ, ∃ u : Fin m → Rˣ,
      (∀ i, s.a i = u i * t ^ (e i)) ∧ nonunits s = Nat.card {i // 0 < e i} := by
  have hirr := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht.symm
  choose e u hu using fun i => IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (diag_ne s i) hirr
  refine ⟨e,u,hu,?_⟩
  have he (i : Fin m) : ¬ IsUnit (s.a i) ↔ 0 < e i := by
    rw [hu]
    cases e i with
    | zero => simp
    | succ n =>
      rw [pow_succ]
      exact iff_of_true (fun h => hirr.not_isUnit
        (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right h))) (Nat.succ_pos _)
  simp only [nonunits,he]

end Source

section Coordinates

variable {R : Type} [CommRing R]

theorem partials_degree {F : MvPolynomial (Cell n) R} (h : F.IsHomogeneous n)
    (xs : List (Cell n)) : (partials F xs).IsHomogeneous (n - xs.length) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    rw [partials,List.length_cons,← Nat.sub_sub]
    exact ih.pderiv

def coefficients (R : Type) [CommRing R] (n j : ℕ) :
    (MvPolynomial.homogeneousSubmodule (Cell n) R j) →ₗ[R] (Mono n j → R) where
  toFun f a := f.val.coeff a.val
  map_add' f g := by funext; simp
  map_smul' c f := by funext; simp

/-- The full finite monomial coordinate system over the ring, including monomials
with repeated cells. -/
theorem coefficient_bijective (R : Type) [CommRing R] (n j : ℕ) :
    Function.Bijective (coefficients R n j) := by
  constructor
  · intro f g he
    apply Subtype.ext
    apply MvPolynomial.ext
    intro a
    by_cases ha : a.degree = j
    · exact congrFun he ⟨a,ha⟩
    have hf : f.val.IsHomogeneous j := f.property
    have hg : g.val.IsHomogeneous j := g.property
    rw [hf.coeff_eq_zero ha,hg.coeff_eq_zero ha]
  intro x
  let f := ∑ a : Mono n j, MvPolynomial.monomial a.val (x a)
  have hf : f.IsHomogeneous j := MvPolynomial.IsHomogeneous.sum _ _ _
      (fun a _ => MvPolynomial.isHomogeneous_monomial _ a.property)
  refine ⟨⟨f,hf⟩,?_⟩
  funext a
  change f.coeff a.val = _
  rw [show f = _ from rfl,MvPolynomial.coeff_sum,Finset.sum_eq_single_of_mem a (mem_univ _)]
  · simp
  intro b _ hb
  rw [MvPolynomial.coeff_monomial,ite_eq_right (fun h => hb (Subtype.ext h))]

def coordinateEquiv (R : Type) [CommRing R] (n j : ℕ) :
    (MvPolynomial.homogeneousSubmodule (Cell n) R j) ≃ₗ[R] (Mono n j → R) :=
  LinearEquiv.ofBijective _ (coefficient_bijective R n j)

theorem quotient_apply (x : Mono n j → R) :
    integralQuotient R n j ((derivativeSpace j (integralPermanent n R)).mkQ x) =
      ((minors n j).projection R).mulVecLin x := by
  rfl

end Coordinates

end
end PermPaper4Barriers.Smith
