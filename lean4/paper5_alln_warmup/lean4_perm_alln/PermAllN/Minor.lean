module
public import PermAllN.RealGrid
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]

/- Select actual rows of an injective rectangular map. -/
omit [DecidableEq C] in
theorem rows_of_inj (f : (C → ℝ) →ₗ[ℝ] (R → ℝ)) (hf : Function.Injective f) :
    ∃ ι : C ↪ R, Function.Injective (fun x i => f x (ι i)) := by
  classical
  let v : R → Dual ℝ (C → ℝ) := fun a => (LinearMap.proj a).comp f
  obtain ⟨T,r,hr,hsp,hli⟩ := exists_linearIndependent' ℝ v
  let _ : Fintype T := Fintype.ofInjective r hr
  let F : (C → ℝ) →ₗ[ℝ] (T → ℝ) := LinearMap.pi (v ∘ r)
  have hi : Function.Injective F := by
    rw [← ker_eq_bot,ker_eq_bot']
    intro x hx
    apply hf
    rw [map_zero]
    funext a
    have ha : v a ∈ Submodule.span ℝ (Set.range (v ∘ r)) := by
      rw [hsp]
      exact Submodule.subset_span ⟨a,rfl⟩
    change v a x = 0
    generalize v a = y at ha ⊢
    induction ha using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact congrFun hx i
    | zero => rfl
    | add _ _ _ _ e g => rw [LinearMap.add_apply,e,g,add_zero]
    | smul _ _ _ h => rw [LinearMap.smul_apply,h,smul_zero]
  have ha := hli.fintype_card_le_finrank
  rw [Subspace.dual_finrank_eq,Module.finrank_pi] at ha
  have hb := finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Module.finrank_pi] at hb
  let e : C ≃ T := Fintype.equivOfCardEq (le_antisymm hb ha)
  refine ⟨⟨r ∘ e,hr.comp e.injective⟩,?_⟩
  intro x y he
  apply hi
  funext t
  obtain ⟨i,rfl⟩ := e.surjective t
  exact congrFun he i

def minorMap {K : Type*} [Field K] (f : (C → K) →ₗ[K] (R → K)) (r : C ↪ R) :
    (C → K) →ₗ[K] (C → K) := LinearMap.pi fun i => (LinearMap.proj (r i)).comp f

omit [Fintype R] in
theorem minor_iff {K : Type*} [Field K] (f : (C → K) →ₗ[K] (R → K)) (r : C ↪ R)
    (A : Matrix R C ℤ) (h : ∀ a i, f (Pi.single i 1) a = (A a i:K)) :
    Function.Injective (minorMap f r) ↔ ((A.submatrix r _root_.id).det : K) ≠ 0 := by
  let M := LinearMap.toMatrix' (minorMap f r)
  have he : (Int.castRingHom K).mapMatrix (A.submatrix r _root_.id) = M := by
    ext i j
    exact (h (r i) j).symm
  have hd : ((A.submatrix r _root_.id).det : K) = M.det := by
    rw [← he,← RingHom.map_det]; rfl
  have hm : M.mulVec = minorMap f r := funext fun x => toMatrix'_mulVec _ x
  rw [hd,← hm,Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem integer_minor {K : Type*} [Field K] [CharZero K]
    (A : Matrix R C ℤ) (f : (C → ℝ) →ₗ[ℝ] (R → ℝ)) (g : (C → K) →ₗ[K] (R → K))
    (hf : ∀ a i, f (Pi.single i 1) a = (A a i:ℝ))
    (hg : ∀ a i, g (Pi.single i 1) a = (A a i:K)) (hi : Function.Injective f) :
    (∃ r : C ↪ R, (A.submatrix r _root_.id).det ≠ 0) ∧ Function.Injective g := by
  obtain ⟨r,hr⟩ := rows_of_inj f hi
  have hne : (A.submatrix r _root_.id).det ≠ 0 := by
    exact_mod_cast (minor_iff f r A hf).mp hr
  have hh := (minor_iff g r A hg).mpr (by exact_mod_cast hne)
  exact ⟨⟨r,hne⟩,fun x y e => hh (funext fun i => congrFun e (r i))⟩

end PermAllN
