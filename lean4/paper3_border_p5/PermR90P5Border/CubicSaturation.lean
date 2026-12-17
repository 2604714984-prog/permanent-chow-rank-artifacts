module

public import PermR90P5Border.SquareZero
public import PermR90P5Border.GraphLift

/-!
Dual saturation by an integral projector.  Applying the projector to the
whole tuple of graph coordinates commutes with reduction of the graph
algebra. This works over a general valuation ring and does not require
choosing an integral basis of the algebra.
-/

@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Cubic
open Expansion Finset LinearMap Module IsLocalRing
variable {F : Type*} [Field F] {ι α : Type*} {m : ℕ}

section Fibers
variable (O : ValuationSubring F) {A : Type*} [CommRing A] [Algebra (ResidueField O) A]
    (B : Subalgebra O (ι → O)) (red : B →+* A)
    (lin : ∀ x : O, red (algebraMap O B x) = algebraMap (ResidueField O) A (residue O x))

include lin in
/-- Reduce after checking the projector equation inside the unsaturated
algebra, not by reading off the common point of its closed fiber. -/
theorem dual_mem_special [Fintype α] (E : Submodule F (α → F))
    (u : α → B) (hu : ∀ i : ι, (fun j => ((u j).val i : F)) ∈ E)
    (l : Dual (ResidueField O) A) :
    (fun j => l (red (u j))) ∈ special O (residue O) residue_surjective E := by
  obtain ⟨P,cols,fixed⟩ := integral_projection O E
  have eq (j : α) : ∑ h, algebraMap O B (P j h) * u h = u j := by
    apply Subtype.ext
    funext i
    apply O.subtype_injective
    change O.subtype (B.val.toRingHom (∑ h, algebraMap O B (P j h) * u h) i) =
      O.subtype ((u j).val i)
    simp only [map_sum,map_mul,Finset.sum_apply,Pi.mul_apply,AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe,Subalgebra.coe_val,Subalgebra.coe_algebraMap]
    exact fixed _ (hu i) j
  have eq' : (fun j => l (red (u j))) =
      ∑ h, l (red (u h)) • fun j => residue O (P j h) := by
    funext j
    have e := congrArg (fun x => l (red x)) (eq j)
    simp only [map_sum,map_mul,lin] at e
    simp only [← Algebra.smul_def,map_smul,smul_eq_mul] at e
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using e.symm
  rw [eq']
  exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _
    ⟨fun j => P j h, cols h, rfl⟩

def evalFrame (Y : Fin 5 → Cell 5 → B) (i : ι) (j : Fin 5) (g : Cell 5) : F :=
  ((Y j g).val i : F)

def row (swap : Bool) (g : Cell 5) := if swap then g.2 else g.1

def column (swap : Bool) (g : Cell 5) := if swap then g.1 else g.2

def rowWord (swap : Bool) (q : Query) : Triple :=
  (row swap q.1,row swap q.2.1,row swap q.2.2)

def colWord (swap : Bool) (q : Query) : Triple :=
  (column swap q.1,column swap q.2.1,column swap q.2.2)

@[simp] theorem row_place (swap : Bool) (r j : Triple) :
    rowWord swap (place swap r j) = r := by cases swap <;> rfl

@[simp] theorem col_place (swap : Bool) (r j : Triple) :
    colWord swap (place swap r j) = j := by cases swap <;> rfl

def moments (k : Type*) [Field k] [Algebra k A] (swap : Bool) (z : Fin 5 → A) :
    (Triple → Dual k A) →ₗ[k] (Query → k) where
  toFun L q := L (colWord swap q) (rowProduct z (rowWord swap q))
  map_add' x y := by funext q; simp
  map_smul' t x := by funext q; simp

theorem moments_place (k : Type*) [Field k] [Algebra k A]
    (swap : Bool) (z : Fin 5 → A) (L : Triple → Dual k A) (r j : Triple) :
    moments k swap z L (place swap r j) = L j (rowProduct z r) := by
  simp [moments]

theorem moments_injective (k : Type*) [Field k] [Algebra k A] [FiniteDimensional k A]
    (swap : Bool) {a : Fin 5} {z : Fin 5 → A} (hz : Uniform k a z)
    (lt : finrank k A < 16) : Function.Injective (moments k swap z) := by
  rw [← ker_eq_bot, ker_eq_bot']
  intro L h
  funext j
  have hzero : Submodule.span k (Set.range (rowProduct z)) ≤ ker (L j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    apply mem_ker.mpr
    rw [← moments_place k swap, h]
    rfl
  rw [hz.cubic_span lt] at hzero
  exact LinearMap.ker_eq_top.mp (top_unique hzero)

variable (Y : Fin 5 → Cell 5 → B) (swap : Bool) (z : Fin 5 → A)
    (form : ∀ j r c, red (Y j (cell swap r c)) = if c = j then z r else 0)

omit [Algebra (ResidueField O) A] in
include form in
theorem reduced_product (j : Triple) (q : Query) :
    red (Y j.1 q.1 * Y j.2.1 q.2.1 * Y j.2.2 q.2.2) =
      if colWord swap q = j then rowProduct z (rowWord swap q) else 0 := by
  have he (s : Fin 5) (g : Cell 5) : red (Y s g) =
      if column swap g = s then z (row swap g) else 0 := by
    have h := form s (row swap g) (column swap g)
    rwa [show cell swap (row swap g) (column swap g) = g by cases swap <;> rfl] at h
  simp only [map_mul,he,colWord,rowWord,rowProduct,Prod.ext_iff]
  split_ifs <;> first | rfl | simp_all

include form lin in
theorem moments_le :
    range (moments (ResidueField O) swap z) ≤ special O (residue O) residue_surjective
      (cube (evalFrame O B Y)) := by
  rintro _ ⟨L,rfl⟩
  let u (j : Triple) (q : Query) := Y j.1 q.1 * Y j.2.1 q.2.1 * Y j.2.2 q.2.2
  have eq : moments (ResidueField O) swap z L =
      ∑ j : Triple, fun q => L j (red (u j q)) := by
    funext q
    simp only [Finset.sum_apply,u,reduced_product O B red Y swap z form,apply_ite (L _),
      map_zero,Finset.sum_ite_eq,mem_univ,↓reduceIte]
    rfl
  rw [eq]
  apply Submodule.sum_mem
  intro j _
  apply dual_mem_special O B red lin _ (u j)
  intro i
  exact Submodule.subset_span ⟨(i,j),rfl⟩

variable [Fintype ι] [FiniteDimensional (ResidueField O) A]

include form lin in
/-- The full ordered cubic span specializes to precisely the dual graph
moments. Rank forces equality, including possible poles at individual parents. -/
theorem saturation (a : Fin 5) (dim : finrank (ResidueField O) A = Fintype.card ι)
    (lt : Fintype.card ι < 16) (hz : Uniform (ResidueField O) a z) :
    special O (residue O) residue_surjective (cube (evalFrame O B Y)) =
      range (moments (ResidueField O) swap z) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (moments_le O B red lin Y swap z form)
  rw [finrank_special,finrank_range_of_inj (moments_injective _ swap hz (dim.trans_lt lt)),
      Module.finrank_pi_fintype,Subspace.dual_finrank_eq,dim,sum_const,card_univ,nsmul_eq_mul,mul_comm]
  exact cube_rank _

end Fibers

section Estimate
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]

def countMap (k : Type*) [Field k] [Algebra k A] (z : Fin 5 → A) :
    (Level 5 3 → ↥(smallSpan k z).dualAnnihilator) →ₗ[k] (Boards 5 3 → k) where
  toFun L b := (L b.2).val (rowProduct z (take3 b.1))
  map_add' x y := by funext b; simp
  map_smul' t x := by funext b; simp

theorem readout_moment (swap : Bool) (f : Grid 5 → k) (hf : f ∈ polarW k 5 3)
    {z : Fin 5 → A} {a : Fin 5} (ha : z a = 1) (h : probe k f ∈ range (moments k swap z)) :
    readout k swap f ∈ range (countMap k z) := by
  obtain ⟨L,hL⟩ := h
  have hkill (j : Triple) : L j ∈ (smallSpan k z).dualAnnihilator := by
    have hle : smallSpan k z ≤ ker (L j) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply mem_ker.mpr
      have he := moments_place k swap z L (a,a,i) j
      rw [hL,repeated_zero _ _ _ hf,rowProduct,ha,one_mul,one_mul] at he
      exact he.symm
    exact (Submodule.mem_dualAnnihilator _).mpr (fun x hx => mem_ker.mp (hle hx))
  refine ⟨fun s => ⟨L (take3 s),hkill _⟩, ?_⟩
  funext b
  change L (take3 b.2) (rowProduct z (take3 b.1)) =
    probe k f (place swap (take3 b.1) (take3 b.2))
  rw [← moments_place k swap,hL]

theorem level_pi (k : Type*) [Field k] (M : Type*) [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] : finrank k (Level 5 3 → M) = 10 * finrank k M := by
  rw [Module.finrank_pi_fintype,sum_const,card_univ,nsmul_eq_mul,level_size]
  rfl

theorem moment_bound [CharZero k] [FiniteDimensional k A] (E : Submodule k (Grid 5 → k))
    (swap : Bool) {z : Fin 5 → A} {a : Fin 5} (ha : z a = 1)
    (h : ∀ f ∈ E, probe k f ∈ range (moments k swap z)) :
    hit E (polarW k 5 3) ≤ 10 * (finrank k A - finrank k (smallSpan k z)) := by
  let S := E ⊓ polarW k 5 3
  let L := (readout k swap).domRestrict S
  have hin : Function.Injective L := by
    rw [← ker_eq_bot,ker_eq_bot']
    intro f hf
    exact Subtype.ext (readout_detect swap f.val f.property.2 hf)
  have hle : range L ≤ range (countMap k z) := by
    rintro _ ⟨f,rfl⟩
    exact readout_moment swap _ f.property.2 ha (h _ f.property.1)
  change finrank k S ≤ _
  rw [← finrank_range_of_inj hin]
  refine (Submodule.finrank_mono hle).trans ((finrank_range_le _).trans ?_)
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (smallSpan k z)
  exact (level_pi k ↥(smallSpan k z).dualAnnihilator).le.trans (Nat.mul_le_mul_left 10 (by omega))
end Estimate

theorem hits_le (T : Table F 5 m) (O : ValuationSubring F) [CharZero (ResidueField O)]
    (I : Finset (Fin m)) {A : Type*} [CommRing A] [Algebra (ResidueField O) A]
    [FiniteDimensional (ResidueField O) A] (B : Subalgebra O (↥I → O)) (red : B →+* A)
    (lin : ∀ x : O, red (algebraMap O B x) = algebraMap (ResidueField O) A (residue O x))
    (Y : Fin 5 → Cell 5 → B) (swap : Bool) (a : Fin 5) (z : Fin 5 → A)
    (dim : finrank (ResidueField O) A = I.card) (lt : I.card < 16)
    (frame : Framed T I (evalFrame O B Y)) (uniform : Uniform (ResidueField O) a z)
    (form : ∀ j r c, red (Y j (cell swap r c)) = if c = j then z r else 0) :
    hits T O 3 I ≤ 10 * (I.card - finrank (ResidueField O) (smallSpan (ResidueField O) z)) := by
  rw [← dim]
  apply moment_bound _ swap uniform.unit
  rw [← saturation O B red lin Y swap z form a (by rwa [Fintype.card_coe])
    (by rwa [Fintype.card_coe]) uniform]
  exact batch_probe T O I _ frame

/-- Recover the frame hypothesis directly from integral graph matrices on
a row or a column. The entry of the common axis is included in Y. -/
theorem framed_graph {T : Table F 5 15} {O : ValuationSubring F} {I : Finset (Fin 15)}
    (B : Subalgebra O (↥I → O)) (Y : Fin 5 → Cell 5 → B) (swap : Bool) (a : Fin 5)
    {U : Finset (Cell 5)} (G : ∀ i : ↥I, PlaneGraph T O i.val U)
    (hu : ∀ u ∈ U, ∃ j, cell swap a j = u)
    (hY : ∀ i : ↥I, ∀ j g, (Y j g).val i =
      (if g = cell swap a j then 1 else 0) + (G i).X (cell swap a j) g) :
    Framed T I (evalFrame O B Y) := by
  intro i k
  rw [PlaneGraph.expand O T i.val U (G i) _ (mem_planes (mem_singleton_self _) k)]
  apply Submodule.sum_mem
  intro u hu'
  apply Submodule.smul_mem
  obtain ⟨j,rfl⟩ := hu _ hu'
  apply Submodule.subset_span
  refine ⟨j,?_⟩
  funext g
  change O.subtype ((Y j g).val i) = _
  simp only [hY,map_add,apply_ite O.subtype,map_one,map_zero,ValuationSubring.subtype_apply]

end PermR90P5Border.Bridge.Cubic

