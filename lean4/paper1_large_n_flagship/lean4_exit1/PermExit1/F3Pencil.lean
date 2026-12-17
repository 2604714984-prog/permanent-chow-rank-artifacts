module

public import PermExit1.F3AbsorbIdentities
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap

variable {K : Type*} [Field K] {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E]

/-- For a maximal-rank A in a pencil, B sends its kernel into its range. The excluded scalars are eigenvalues on the range. -/
theorem pencilRange [Infinite K] (A B : E →ₗ[K] F)
    (h : ∀ t : K, finrank K (range (B - t • A)) ≤ finrank K (range A))
    {x : E} (hx : A x = 0) : B x ∈ range A := by
  by_contra bad
  let Q := (Submodule.span K {B x}).mkQ
  let I := Q.comp (range A).subtype
  have ki : ker I = ⊥ := by
    apply ker_eq_bot'.mpr
    intro z hz
    obtain ⟨c,ec⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.Quotient.mk_eq_zero (Submodule.span K {B x})).mp (show Q z.val = 0 from hz))
    by_cases hc : c = 0
    · apply Subtype.ext
      rw [← ec,hc,zero_smul];rfl
    exact (bad ((Submodule.smul_mem_iff _ hc).mp (ec.symm ▸ z.property))).elim
  obtain ⟨π,hπ⟩ := I.exists_leftInverse_of_injective ki
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let R : Module.End K (range A) := π.comp (Q.comp (B.comp s))
  obtain ⟨t,ht⟩ := R.finite_hasEigenvalue.exists_notMem
  let P := B - t • A
  have k (v : range A) (hv : Q (P (s v)) = 0) : v = 0 := by
    by_contra ne
    apply ht
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,ne⟩
    have aw : A (s v) = v.val := congrArg Subtype.val (LinearMap.congr_fun hs v)
    change Q (B (s v) - t • A (s v)) = 0 at hv
    rw [map_sub,map_smul,aw] at hv
    change π (Q (B (s v))) = _
    rw [sub_eq_zero.mp hv,map_smul]
    exact congrArg (t • ·) (LinearMap.congr_fun hπ v)
  have hi : Function.Injective (P.comp s) := by
    rw [← ker_eq_bot,ker_eq_bot']
    intro v hv
    apply k
    exact (congrArg Q hv).trans (map_zero Q)
  have eq := Submodule.eq_of_le_of_finrank_le (range_comp_le_range s P)
    ((h t).trans (finrank_range_of_inj hi).ge)
  have m : B x ∈ range (P.comp s) := eq.symm ▸ (show B x ∈ range P from ⟨x,by simp [P,hx]⟩)
  obtain ⟨v,hv⟩ := m
  have ev := k v (by
    change Q ((P.comp s) v) = 0
    rw [hv]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_singleton _)))
  rw [ev,map_zero] at hv
  exact bad (hv ▸ (range A).zero_mem)

theorem bestRow [Infinite K] (R : Submodule K (E →ₗ[K] F)) (P : Submodule K F) :
    ∃ A ∈ R, ∀ B ∈ R, ∀ x, A x ∈ P → ∃ t, B x - A t ∈ P := by
  let score (A : E →ₗ[K] F) := finrank K (range (P.mkQ.comp A))
  have hf : (score '' (R : Set (E →ₗ[K] F))).Finite :=
    (Set.finite_Iic (finrank K E)).subset (by
      rintro _ ⟨B,_,rfl⟩
      exact finrank_range_le _)
  obtain ⟨m,h,hm⟩ := hf.toFinset.exists_max_image id
    ⟨_,hf.mem_toFinset.mpr ⟨0,R.zero_mem,rfl⟩⟩
  obtain ⟨A,hA,rfl⟩ := hf.mem_toFinset.mp h
  refine ⟨A,hA,?_⟩
  intro B hB x hx
  have mx (t : K) : finrank K (range (P.mkQ.comp B - t • P.mkQ.comp A)) ≤ score A := by
    rw [show P.mkQ.comp B - t • P.mkQ.comp A = P.mkQ.comp (B - t • A) from by ext;simp]
    exact hm _ (hf.mem_toFinset.mpr ⟨_,R.sub_mem hB (R.smul_mem t hA),rfl⟩)
  obtain ⟨z,hz⟩ := pencilRange (P.mkQ.comp A) (P.mkQ.comp B) mx (x := x)
    ((Submodule.Quotient.mk_eq_zero _).mpr hx)
  refine ⟨z,(Submodule.Quotient.mk_eq_zero P).mp ?_⟩
  change P.mkQ (B x - A z) = 0
  rw [map_sub,sub_eq_zero]
  exact hz.symm

end PermExit1.F3
