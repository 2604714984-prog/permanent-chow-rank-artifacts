module
public import PermR107Core.BudgetBlocks
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Algebra.Bilinear

@[expose] public section
noncomputable section
namespace PermR107Core
open Module Finset

variable {K A X : Type*} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    {a r b t : ℕ}

def symProduct (basis : Fin r → A) (t : ℕ) (s : Sym (Fin r) t) :=
  (s.val.map basis).prod

/-- Products of dependent, proportional, or repeated slots all lie in
the span indexed by symmetric monomials. -/
theorem slot_product_mem_span (basis : Fin r → A) (slots : Fin a → A)
    (h : ∀ i, slots i ∈ Submodule.span K (Set.range basis))
    (S : Finset (Fin a)) :
    (∏ i ∈ S, slots i) ∈ Submodule.span K (Set.range (symProduct basis S.card)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,card_empty]
    exact Submodule.subset_span ⟨⟨0,rfl⟩,by simp [symProduct]⟩
  | @insert i S hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi]
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (LinearMap.mul K A)
      ?_ _ _ (h i) ih
    rintro _ ⟨j,rfl⟩ _ ⟨s,rfl⟩
    exact Submodule.subset_span ⟨Sym.cons j s,by simp [symProduct,Sym.cons]⟩

/-- The coordinates are evaluations of actual products against a linear
functional for each outside choice. This derives the projection rank bound
without presupposing a factorization matrix or the dimension of Sym^t. -/
theorem slot_projection_rank (basis : Fin r → A) (slots : Fin a → A)
    (h : ∀ i, slots i ∈ Submodule.span K (Set.range basis))
    (S : Fin (a.choose t) → Finset (Fin a)) (hS : ∀ i, (S i).card = t)
    (φ : Fin b → X →ₗ[K] A →ₗ[K] K)
    (P : X →ₗ[K] (Fin b × Fin (a.choose t) → K))
    (hP : ∀ x j i, P x (j,i) = φ j x (∏ z ∈ S i, slots z)) :
    finrank K (LinearMap.range P) ≤ b * blockCap a r t := by
  classical
  let E : X →ₗ[K] (Fin b × Sym (Fin r) t → K) :=
    { toFun := fun x ji => φ ji.1 x (symProduct basis t ji.2)
      map_add' := by intros; funext; simp
      map_smul' := by intros; funext; simp }
  have hker : E.ker ≤ P.ker := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    funext ⟨j,i⟩
    rw [hP]
    have hsub : Submodule.span K (Set.range (symProduct basis t)) ≤ (φ j x).ker := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨s,rfl⟩
      exact congrFun hx (j,s)
    have hm := slot_product_mem_span basis slots h (S i)
    rw [hS i] at hm
    exact hsub hm
  have hrank : finrank K (LinearMap.range P) ≤ finrank K (LinearMap.range E) := by
    have h₁ := E.finrank_range_add_finrank_ker
    have h₂ := P.finrank_range_add_finrank_ker
    have h₃ := Submodule.finrank_mono hker
    omega
  rw [blockCap,mul_min]
  refine le_min ?_ (hrank.trans ?_)
  · simpa [finrank_pi] using P.range.finrank_le
  · simpa [finrank_pi,Sym.card_sym_eq_choose] using E.range.finrank_le

end PermR107Core

namespace PermR107Core
open Module Finset

/-- Instantiate the symmetric-power bound with the actual span rank r.
A basis is chosen in that span, with no basis requirement on the slots. -/
theorem slot_projection_rank_of_span {K A X : Type*} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X] {a r b t : ℕ}
    (slots : Fin a → A) (hr : finrank K (Submodule.span K (Set.range slots)) = r)
    (S : Fin (a.choose t) → Finset (Fin a)) (hS : ∀ i, (S i).card = t)
    (φ : Fin b → X →ₗ[K] A →ₗ[K] K)
    (P : X →ₗ[K] (Fin b × Fin (a.choose t) → K))
    (hP : ∀ x j i, P x (j,i) = φ j x (∏ z ∈ S i, slots z)) :
    finrank K (LinearMap.range P) ≤ b * blockCap a r t := by
  let U := Submodule.span K (Set.range slots)
  have : Module.Finite K U := Module.Finite.span_of_finite K (Set.finite_range slots)
  let B := Module.finBasisOfFinrankEq K U hr
  let e : Fin r → A := fun i => (B i).val
  apply slot_projection_rank e slots _ S hS φ P hP
  intro i
  have hsub : Submodule.span K (Set.range B) ≤
      (Submodule.span K (Set.range e)).comap U.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨j,rfl⟩
  rw [B.span_eq] at hsub
  let x : U := ⟨slots i,Submodule.subset_span ⟨i,rfl⟩⟩
  exact hsub (show x ∈ (⊤ : Submodule K U) from Submodule.mem_top)

end PermR107Core
