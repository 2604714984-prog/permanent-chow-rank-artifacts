module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Interval
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.CharZero.Infinite

open Finset Module
noncomputable section
namespace PermPaper4Barriers.Band
open Matrix MvPolynomial
/- The coordinate and maximal-minor lemmas below are adapted from the frozen
   Coordinates and GenericRank modules in lean4_x3x4_barriers. -/
public section
section

variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype ι]

theorem pivots (u : V →ₗ[K] (ι → K)) (hu : Function.Injective u) :
    ∃ B : Finset ι, B.card = finrank K V ∧
      Function.Bijective (fun x : V => fun i : B => u x i) := by
  classical
  let f : ι → Module.Dual K V := fun i => (LinearMap.proj i).comp u
  obtain ⟨κ,a,ha,hsp,hi⟩ := exists_linearIndependent' K f
  let : Fintype κ := Fintype.ofInjective _ ha
  let B := univ.image a
  let L : V →ₗ[K] (B → K) := LinearMap.pi fun i => f i
  have hj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h : Submodule.span K (Set.range f) ≤ LinearMap.ker (Module.Dual.eval K V x) := by
      rw [← hsp,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact congrFun hx ⟨a i,mem_image_of_mem _ (mem_univ _)⟩
    apply hu
    rw [map_zero]
    funext i
    exact h (Submodule.subset_span (Set.mem_range_self (f := f) i))
  have hdim : finrank K V = finrank K (B → K) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hj) ?_
    rw [finrank_pi,Fintype.card_coe, card_image_of_injective _ ha, card_univ]
    simpa using hi.fintype_card_le_finrank
  refine ⟨B, by simpa using hdim.symm, hj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hj

end
variable {K I A B : Type} [Field K] [Fintype A] [Fintype B]

theorem minor (M : Matrix B A K) :
    ∃ (r : Fin M.rank → B) (c : Fin M.rank → A), Function.Injective c ∧
      (M.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨κ,f,hf,he,hi⟩ := exists_linearIndependent' K M.col
  let : Fintype κ := Fintype.ofInjective _ hf
  have hκ : Fintype.card κ = M.rank := by
    rw [rank_eq_finrank_span_cols,← he,finrank_span_eq_card hi]
  let e := Fintype.equivFinOfCardEq hκ
  let c := f ∘ e.symm
  let L := (M.submatrix id c).mulVecLin
  have hj : Function.Injective L :=
    Matrix.mulVec_injective_iff.mpr (hi.comp _ e.symm.injective)
  obtain ⟨S,hs,hp⟩ := pivots L hj
  rw [finrank_pi,Fintype.card_fin] at hs
  let d := Fintype.equivFinOfCardEq (show Fintype.card S = M.rank by simpa using hs)
  let r : Fin M.rank → B := fun j => (d.symm j).val
  refine ⟨r,c,hf.comp e.symm.injective,?_⟩
  suffices hu : Function.Injective (M.submatrix r c).mulVec from
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hu)).ne_zero
  intro x y h
  apply hp.1
  funext i
  obtain ⟨j,rfl⟩ := d.symm.surjective i
  exact congrFun h j

omit [Fintype B] in
theorem minor_le {l : ℕ} {M : Matrix B A K} {r : Fin l → B} {c : Fin l → A}
    (h : (M.submatrix r c).det ≠ 0) : l ≤ M.rank := by
  simpa [rank_of_det_ne_zero h] using M.rank_submatrix_le r c

theorem open_minor (M : Matrix B A (MvPolynomial I K)) (x : I → K) :
    ∃ p : MvPolynomial I K, eval x p ≠ 0 ∧
      ∀ y, eval y p ≠ 0 → (M.map (eval x)).rank ≤ (M.map (eval y)).rank := by
  obtain ⟨r,c,_,h⟩ := minor (M.map (eval x))
  refine ⟨(M.submatrix r c).det,?_,?_⟩
  · rw [RingHom.map_det]
    exact h
  intro y hy
  rw [RingHom.map_det] at hy
  exact minor_le (r := r) (c := c) hy

variable {J T U W : Type} [Fintype J] [DecidableEq J] [Fintype T] [Fintype U] [Fintype W]

/- Exact cross interpolation at a maximal minor. -/
omit [Fintype B] in
theorem skeleton (M : Matrix B A K) (r : J → B) (c : J → A)
    (hm : (M.submatrix r c).det ≠ 0) (hr : M.rank ≤ Fintype.card J) :
    M = M.submatrix id c * (M.submatrix r c)⁻¹ * M.submatrix r id := by
  let P := M.submatrix id c
  have hcol : LinearMap.range P.mulVecLin = LinearMap.range M.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
      apply Submodule.span_mono
      rintro _ ⟨j,rfl⟩
      exact ⟨c j,rfl⟩
    · exact hr.trans ((rank_of_det_ne_zero hm).symm.le.trans (P.rank_submatrix_le r id))
  ext i j
  have hj : M.col j ∈ LinearMap.range P.mulVecLin := by
    rw [hcol,Matrix.range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self j)
  obtain ⟨x,hx⟩ := hj
  have hy : (M.submatrix r id).col j = (M.submatrix r c) *ᵥ x := funext fun k =>
    (congrFun hx (r k)).symm
  change M.col j i = (_ * M.submatrix r id).col j i
  rw [col_mul_eq_mulVec_col, hy, mulVec_mulVec, Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm), Matrix.mul_one]
  exact (congrFun hx i).symm

omit [Fintype A] [Fintype B] in
theorem matching {M : Matrix J J K} (hm : M.det ≠ 0) :
    ∃ π : Equiv.Perm J, ∀ j, M (π j) j ≠ 0 := by
  by_contra! he
  apply hm
  rw [Matrix.det_apply]
  apply sum_eq_zero
  intro π _
  obtain ⟨j,hj⟩ := he π
  rw [prod_eq_zero (f := fun i => M (π i) i) (mem_univ j) hj,smul_zero]

omit [DecidableEq J] [Fintype B] in
theorem double_loss (D : Matrix B T K) (L : Matrix T A K) (Z : Matrix T U K)
    (E : Matrix W T K) (hz : D * Z = 0) (he : E * L = 0) (hoz : E * Z = 0)
    (hi : Z.rank = Fintype.card U) (hj : E.rank = Fintype.card W) :
    (D*L).rank + Fintype.card U + Fintype.card W ≤ Fintype.card T := by
  let S := LinearMap.ker E.mulVecLin
  let D' := D.mulVecLin.domRestrict S
  have h₁ : (D*L).rank ≤ finrank K (LinearMap.range D') := by
    apply Submodule.finrank_mono
    rw [mulVecLin_mul,LinearMap.range_comp,LinearMap.range_domRestrict]
    apply Submodule.map_mono
    rw [LinearMap.range_le_ker_iff,← mulVecLin_mul,he]
    simp
  have h₂ : Fintype.card U ≤ finrank K (LinearMap.ker D') := by
    have hsub : LinearMap.range Z.mulVecLin ≤ S := by
      rw [LinearMap.range_le_ker_iff,← mulVecLin_mul,hoz]
      simp
    let Z' := Z.mulVecLin.codRestrict S fun u => hsub (LinearMap.mem_range_self _ u)
    have hin : Function.Injective Z.mulVecLin := by
      rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
      have h := Z.mulVecLin.finrank_range_add_finrank_ker
      rw [finrank_pi] at h
      unfold Matrix.rank at hi
      omega
    have hi' : Function.Injective Z' := fun _ _ h => hin (congrArg Subtype.val h)
    rw [← finrank_pi K,← LinearMap.finrank_range_of_inj hi']
    apply Submodule.finrank_mono
    rw [LinearMap.range_le_ker_iff]
    change D.mulVecLin.comp Z.mulVecLin = 0
    rw [← mulVecLin_mul,hz]
    simp
  have h := D'.finrank_range_add_finrank_ker
  have h' := E.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at h'
  unfold Matrix.rank at hj
  change _ + finrank K S = _ at h'
  omega

end
end PermPaper4Barriers.Band
