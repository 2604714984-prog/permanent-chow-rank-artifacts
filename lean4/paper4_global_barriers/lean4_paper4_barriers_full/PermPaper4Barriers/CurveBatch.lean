module
public import PermPaper4Barriers.CurveB
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FinCases

open Finset Module MvPolynomial
open scoped Classical
noncomputable section
namespace PermPaper4Barriers.CurveA
open Curve
@[expose] public section

variable {n : ℕ} (K : Type) [Field K]

structure Three (J : Columns n 3) where
  a : Fin n
  b : Fin n
  c : Fin n
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  cols : J.val = {a,b,c}

def pick (J : Columns n 3) : Three J :=
  Classical.choice (show Nonempty (Three J) from by
    obtain ⟨a,b,c,h,g,k,z⟩ := card_eq_three.mp J.property
    exact ⟨⟨a,b,c,h,g,k,z⟩⟩)

theorem pick_prod {M : Type} [CommMonoid M] (J : Columns n 3) (f : Fin n → M) :
    ∏ i ∈ J.val, f i = f (pick J).a * f (pick J).b * f (pick J).c := by
  rw [(pick J).cols,prod_insert (by simp [(pick J).ab,(pick J).ac]),
    prod_insert (by simp [(pick J).bc]),prod_singleton,mul_assoc]

def space (j : ℕ) (S : Finset (Signs n)) :=
  Submodule.span (RatFunc K) (Set.range (fun p : Columns n j × ↥S =>
    generic (∏ c ∈ p.1.val, curveASlot K n p.2.val c)))

def limit (j : ℕ) (S : Finset (Signs n)) := special (space K j S)

theorem include_space {j : ℕ} {S T : Finset (Signs n)} (h : S ⊆ T) :
    space K j S ≤ space K j T := by
  apply Submodule.span_mono
  rintro _ ⟨⟨J,s⟩,rfl⟩
  exact ⟨(J,⟨s.val,h s.property⟩),rfl⟩

theorem include_limit {j : ℕ} {S T : Finset (Signs n)} (h : S ⊆ T) :
    limit K j S ≤ limit K j T := by
  apply Submodule.span_mono
  rintro _ ⟨p,rfl⟩
  exact ⟨⟨p.val,include_space K h p.property⟩,rfl⟩

theorem homogeneous (j : ℕ) (S : Finset (Signs n)) : space K j S ≤
    homogeneousSubmodule (Fin n × Fin n) (RatFunc K) j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨J,s⟩,rfl⟩
  have h (c : Fin n) : (generic (curveASlot K n s.val c)).IsHomogeneous 1 := by
    unfold generic curveASlot
    rw [map_sum]
    apply IsHomogeneous.sum
    intro i _
    rw [_root_.map_mul,map_C,map_X]
    exact (isHomogeneous_X ..).C_mul _
  change (generic (∏ c ∈ J.val, curveASlot K n s.val c)).IsHomogeneous j
  simpa only [generic,map_prod,J.property,sum_const,smul_eq_mul,mul_one] using
    IsHomogeneous.prod J.val (fun c => generic (curveASlot K n s.val c)) (fun _ => 1) (fun c _ => h c)

theorem limit_finite (j : ℕ) (S : Finset (Signs n)) : FiniteDimensional K (limit K j S) := by
  have := finite_lattice (space K j S) (homogeneous K j S)
  obtain ⟨m,c⟩ := Module.basisOfFiniteTypeTorsionFree' (R := Polynomial K) (M := lattice (space K j S))
  rw [limit,special_basis (space K j S) c]
  exact Module.Finite.span_of_finite K (Set.finite_range _)

theorem cap (j : ℕ) (S : Finset (Signs n)) :
    finrank K (limit K j S) ≤ Fintype.card (Columns n j) * S.card := by
  let V := space K j S
  have hh : V = Submodule.span (RatFunc K)
      (Set.range (fun f : lattice V => generic f.val)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨J,s⟩,rfl⟩
      apply Submodule.subset_span
      exact ⟨⟨∏ c ∈ J.val, curveASlot K n s.val c,Submodule.subset_span ⟨(J,s),rfl⟩⟩,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨f,rfl⟩
      exact f.property
  rw [limit,saturated_rank V (homogeneous K j S) hh]
  let w := fun p : Columns n j × ↥S => generic (∏ c ∈ p.1.val, curveASlot K n p.2.val c)
  refine (finrank_span_le_card (R := RatFunc K) (Set.range w)).trans ?_
  rw [Set.toFinset_card]
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_range_le w

end
end PermPaper4Barriers.CurveA
