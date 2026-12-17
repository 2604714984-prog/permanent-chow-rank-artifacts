module

public import PermExit1.CommonRank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
noncomputable section
namespace PermExit1.Bridge
open Module LinearMap

variable {F E : Type*} [Field F] [Field E] (σ : F →+* E)
    {I J : Type*}

theorem minorMap (A : Matrix I J F) {d : ℕ} (r : Fin d → I) (c : Fin d → J) :
    ((A.map σ).submatrix r c).det = σ (A.submatrix r c).det :=
  (σ.map_det _).symm

def ext (U : Submodule F (I → F)) : Submodule E (I → E) :=
  Submodule.span E ((fun x : I → F ↦ σ ∘ x) '' (U : Set (I → F)))

theorem intoExt {U : Submodule F (I → F)} {x : I → F} (h : x ∈ U) :
    σ ∘ x ∈ ext σ U := Submodule.subset_span ⟨_, h, rfl⟩

theorem ext_le {U : Submodule F (I → F)} {W : Submodule E (I → E)}
    (h : ∀ x ∈ U, σ ∘ x ∈ W) : ext σ U ≤ W :=
  Submodule.span_le.mpr (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)

theorem extMono {U V : Submodule F (I → F)} (h : U ≤ V) : ext σ U ≤ ext σ V :=
  ext_le σ fun _ hx ↦ intoExt σ (h hx)

theorem supExt (U V : Submodule F (I → F)) :
    ext σ (U ⊔ V) = ext σ U ⊔ ext σ V := by
  refine le_antisymm (ext_le σ ?_) (sup_le (extMono σ le_sup_left) (extMono σ le_sup_right))
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [show σ ∘ (a + b) = σ ∘ a + σ ∘ b by ext; simp]
  exact Submodule.add_mem_sup (intoExt σ ha) (intoExt σ hb)

variable [Fintype I]

theorem imageExt (A : Matrix J I F) :
    ext σ (range A.mulVecLin) = range (A.map σ).mulVecLin := by
  apply le_antisymm
  · apply ext_le
    rintro _ ⟨v,rfl⟩
    exact ⟨σ ∘ v, funext fun i ↦ (σ.map_mulVec A v i).symm⟩
  · rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact intoExt σ (Submodule.subset_span (Set.mem_range_self i))

theorem dimExt (U : Submodule F (I → F)) : finrank E (ext σ U) = finrank F U := by
  classical
  let e := (finBasis F U).equivFun.symm
  let f := U.subtype.comp e.toLinearMap
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective
    (ker_eq_bot.mpr (U.injective_subtype.comp e.injective))
  let A := toMatrix' f
  let B := toMatrix' g
  have hBA : B * A = 1 := by
    rw [← toMatrix'_comp, hg, toMatrix'_id]
  have h' : (B.map σ) * (A.map σ) = 1 := by
    rw [← Matrix.map_mul, hBA, Matrix.map_one σ (map_zero σ) (map_one σ)]
  have hi : Function.Injective (A.map σ).mulVecLin := by
    apply injective_of_comp_eq_id _ (B.map σ).mulVecLin
    rw [← Matrix.mulVecLin_mul, h', Matrix.mulVecLin_one]
  have hr : range A.mulVecLin = U := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', range_comp,
      LinearEquiv.range, Submodule.map_subtype_top]
  calc
    _ = finrank E (range (A.map σ).mulVecLin) := by rw [← imageExt, hr]
    _ = _ := by rw [finrank_range_of_inj hi, finrank_pi, Fintype.card_fin]

theorem rankMap [Fintype J] (A : Matrix J I F) : (A.map σ).rank = A.rank := by
  rw [Matrix.rank, Matrix.rank, ← imageExt, dimExt]

variable [Fintype J]

theorem kerExt (A : Matrix J I F) :
    ext σ (ker A.mulVecLin) = ker (A.map σ).mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply ext_le
    intro x hx
    rw [mem_ker] at *
    change A.mulVec x = 0 at hx
    funext i
    exact (σ.map_mulVec A x i).symm.trans (by simp [hx])
  · have h := A.mulVecLin.finrank_range_add_finrank_ker
    have h' := (A.map σ).mulVecLin.finrank_range_add_finrank_ker
    rw [← imageExt, dimExt, finrank_pi] at h'
    rw [finrank_pi] at h
    rw [dimExt]
    omega

theorem meetExt (U V : Submodule F (I → F)) :
    ext σ (U ⊓ V) = ext σ U ⊓ ext σ V := by
  apply Submodule.eq_of_le_of_finrank_eq (le_inf (extMono σ inf_le_left) (extMono σ inf_le_right))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (ext σ U) (ext σ V)
  rw [← supExt, dimExt, dimExt, dimExt] at h
  rw [dimExt]
  have := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

omit [Fintype J] in
theorem preDim (A : Matrix J I F) (B : Submodule F (J → F)) :
    finrank F (B.comap A.mulVecLin) =
      finrank F ↥(range A.mulVecLin ⊓ B) + finrank F (ker A.mulVecLin) := by
  have h := restrict_rank_add A.mulVecLin (B.comap A.mulVecLin)
  unfold rk at h
  rw [range_domRestrict, Submodule.map_comap_eq, inf_eq_right.mpr
    (show ker A.mulVecLin ≤ B.comap A.mulVecLin from fun x hx ↦
      show A.mulVecLin x ∈ B by rw [mem_ker.mp hx]; exact B.zero_mem)] at h
  exact h.symm

theorem liftExt (A : Matrix J I F) (B : Submodule F (J → F)) :
    ext σ (B.comap A.mulVecLin) = (ext σ B).comap (A.map σ).mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply ext_le
    intro x hx
    rw [Submodule.mem_comap]
    rw [show (A.map σ).mulVecLin (σ ∘ x) = σ ∘ A.mulVecLin x from
      funext fun i ↦ (σ.map_mulVec A x i).symm]
    exact intoExt σ hx
  · rw [dimExt, preDim, preDim, ← kerExt, ← imageExt, ← meetExt, dimExt, dimExt]

theorem quotDim (U V : Submodule F (I → F)) (h : U ≤ V) :
    finrank F (V ⧸ U.comap V.subtype) + finrank F U = finrank F V := by
  have e := (U.comap V.subtype).finrank_quotient_add_finrank
  rwa [← V.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr h] at e

theorem quotDimExt (U V : Submodule F (I → F)) (h : U ≤ V) :
    finrank F (V ⧸ U.comap V.subtype) =
      finrank E (ext σ V ⧸ (ext σ U).comap (ext σ V).subtype) := by
  have he := quotDim _ _ (extMono σ h)
  rw [dimExt, dimExt] at he
  exact Nat.add_right_cancel ((quotDim U V h).trans he.symm)

end PermExit1.Bridge
