module

public import PermExit1P2.SamplePlan
public import PermExit1P2.HeadCosts

public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable [CharZero K] {I : P2BridgeInterface K n}

/-- The F1 inputs use the actual product in a commutative algebra,
and restriction of the perfect top pairing to the opposite image. -/
theorem ColumnLaws.ofProducts {R : Type u} [CommRing R] [Algebra K R]
    (linear : (Fin n × Fin n → K) →ₗ[K] R)
    (eval : ∀ k, k ≤ n → ∀ y ∈ I.phi L k, ∃ f : R →ₗ[K] K,
      ∀ T : Word n k, y T = f (∏ i ∈ T.val, linear (L i)))
    (topPair : ∀ j, ∀ hj : j ≤ n,
      ∃ e : Layer K n j ≃ₗ[K] Module.Dual K (Layer K n (n-j)),
        I.outer L j hj = LinearMap.ker ((I.phi L (n-j)).dualRestrict.comp e.toLinearMap)) :
    ColumnLaws I L := by
  constructor
  · intro k hk y hy T _
    obtain ⟨f,hf⟩ := eval k hk y hy
    refine ⟨f.comp ((LinearMap.mulRight K (∏ i ∈ T, linear (L i))).comp linear),?_⟩
    intro i hi h
    rw [hf]
    dsimp only
    rw [prod_insert hi]
    rfl
  · intro j hj
    obtain ⟨e,he⟩ := topPair j hj
    let U := I.phi L (n-j)
    let f := U.dualRestrict.comp e.toLinearMap
    have h : Function.Surjective f := (Subspace.dualRestrict_surjective (W:=U)).comp e.surjective
    have a := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr h,finrank_top,Subspace.dual_finrank_eq] at a
    have b : finrank K (Layer K n j) = n.choose j := by
      unfold Layer
      rw [finrank_pi,Fintype.card_congr (layerWords n j),Fintype.card_coe,card_powersetCard,
        card_univ,Fintype.card_fin]
    rw [b,add_comm] at a
    rw [he]
    unfold dim
    exact_mod_cast a
