module
public import PermExit4.Open

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4

variable {K X M V : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup V] [Module K V] {R : Subalgebra K (X → K)}
  [FiniteDimensional K M]

theorem regular_det {T : X → Module.End K M} (h : ∀ w, Regular R (fun x => T x w)) :
    (fun x => LinearMap.det (T x)) ∈ R := by
  classical
  let b := finBasis K M
  let mat : Matrix (Fin (finrank K M)) (Fin (finrank K M)) R :=
    Matrix.of fun i j => ⟨_,h (b j) (b.coord i)⟩
  have eq : (fun x => LinearMap.det (T x)) = (mat.det : X → K) := by
    funext x
    let e := (Pi.evalRingHom (fun _ : X => K) x).comp R.val.toRingHom
    change LinearMap.det (T x) = e mat.det
    rw [← LinearMap.det_toMatrix b, RingHom.map_det]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    rfl
  rw [eq]
  exact mat.det.property

omit [FiniteDimensional K M] in
theorem right_section (f : M →ₗ[K] V) :
    ∃ l : V →ₗ[K] M, ∀ w, f (l (f w)) = f w := by
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨l,hl⟩ := g.exists_extend
  refine ⟨l,fun w => ?_⟩
  have he := LinearMap.congr_fun hl (f.rangeRestrict w)
  have hf := LinearMap.congr_fun hg (f.rangeRestrict w)
  change l (f w) = g _ at he
  rw [he]
  exact congrArg Subtype.val hf

/-- A nonzero determinant protecting both relations and the constant column. -/
theorem stable_kernel (D : X → M →ₗ[K] V) (t : M →ₗ[K] K) (o : X)
    (hD : ∀ w, Regular R (fun x => D x w))
    (lift : ∀ w, D o w = 0 → ∃ f : X → M, Regular R f ∧ f o = w ∧
      ∀ x, D x (f x) = 0 ∧ t (f x) = 0) :
    ∃ p ∈ R, p o ≠ 0 ∧ ∀ x, p x ≠ 0 → ∀ w, D x w = 0 → t w = 0 := by
  classical
  obtain ⟨l,hl⟩ := right_section (D o)
  let b := finBasis K M
  choose f hf he hz using fun i => lift (b i - l (D o (b i))) (by rw [map_sub, hl, sub_self])
  let T := fun x => (l.comp (D x)) + b.constr K (fun i => f i x)
  have eq (x) (i) : T x (b i) = l (D x (b i)) + f i x := by simp [T]
  have ho : T o = LinearMap.id := by
    apply b.ext
    intro i
    rw [eq, he, LinearMap.id_apply]
    abel
  have hr (w : M) : Regular R (fun x => T x w) := by
    conv => arg 2; ext x; rw [← b.sum_repr w, map_sum]
    simp only [map_smul, eq]
    exact regular_sum _ (f := fun i x => (b.repr w) i • (l (D x (b i)) + f i x))
      fun i _ => Regular.smul (g := fun _ => (b.repr w) i) (R.algebraMap_mem _)
        (((hD _).map l).add (hf i))
  refine ⟨_,regular_det hr, by simp [ho], ?_⟩
  intro x hx
  have inj : Function.Injective (T x) := ((T x).equivOfDetNeZero hx).injective
  have hT (w : M) (hw : D x w = 0) : D x (T x w) = 0 ∧ t (T x w) = 0 := by
    rw [show T x w = l (D x w) + b.constr K (fun i => f i x) w from rfl, hw, map_zero,
      zero_add, Basis.constr_apply, Finsupp.sum]
    constructor
    · rw [map_sum]
      exact sum_eq_zero fun i _ => by rw [map_smul, (hz i x).1, smul_zero]
    · rw [map_sum]
      exact sum_eq_zero fun i _ => by rw [map_smul, (hz i x).2, smul_zero]
  let E : Module.End K (LinearMap.ker (D x)) :=
    (T x).restrict fun w hw => (hT w hw).1
  have hi : Function.Injective E := fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  intro w hw
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hi ⟨w,hw⟩
  have hv' : T x v = w := congrArg Subtype.val hv
  rw [← hv']
  exact (hT v v.property).2

end PermExit4

