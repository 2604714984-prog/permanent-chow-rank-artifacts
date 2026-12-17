module

public import PermExit1P2.QuadDot

@[expose] public section
noncomputable section
namespace Perm86.P2.Quad
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {src : P2NumericInterface} {e : EndPlan src}

variable {U : Flags n} {J : Space K n 2}

theorem interiorOfRanks (v : ranks J U e) (hu : 0 < (U.card:ℝ)) : target J U e.quadratic.γ := by
  have empty : deg U ∅ ∈ hullSet U J := ⟨∅,⟨empty_subset _,by simp⟩,rfl⟩
  apply strictInterior ((Set.toFinite _).image (deg U)) ⟨_,empty⟩
  intro ξ hn
  have hg := e.interior.2.2.1
  by_cases h : 0 ≤ ∑ i, ξ i
  · let P := ∑ i, max (ξ i) 0
    have hp : 0 < P := positiveMass ξ hn h
    let c := (U.card:ℝ)/P
    have hc : 0 < c := div_pos hu hp
    let η := fun i : Fin n => if hi : i ∈ U then c*ξ ⟨i,hi⟩ else 0
    have hi : ∀ i : U, η i = c*ξ i := fun i => by simp [η,i.property]
    have s : 0 ≤ ∑ i ∈ U, η i := by
      rw [← sum_attach,attach_eq_univ]
      simp_rw [hi,← mul_sum]
      exact mul_nonneg hc.le h
    have z : ∑ i ∈ U, max (η i) 0 = (U.card:ℝ) := by
      rw [← sum_attach,attach_eq_univ]
      have id (i : U) : max (η i) 0 = c*max (ξ i) 0 := by
        rw [hi,mul_max_of_nonneg _ _ hc.le,mul_zero]
      simp_rw [id,← mul_sum]
      exact div_mul_cancel₀ _ hp.ne'
    obtain ⟨I,g⟩ := pick J U η
    have w := strictWeight v g hu s z
    refine ⟨deg U I,⟨I,⟨g.1,g.2.1⟩,rfl⟩,?_⟩
    have mul (x : U → ℝ) : c*scalarPair ξ x = scalarPair (fun i : U => η i) x := by
      simp only [scalarPair,hi,mul_sum,mul_assoc]
    apply lt_of_mul_lt_mul_left _ hc.le
    rw [mul,mul,pairing g.1]
    have a : ∑ i ∈ U, η i ≤ (U.card:ℝ) :=
      (sum_le_sum fun i _ => le_max_left (η i) 0).trans_eq z
    rw [← sum_attach,attach_eq_univ] at a
    unfold scalarPair
    rw [← sum_mul]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right a (by positivity :
      0 ≤ e.quadratic.γ*U.card)).trans_eq (by ring)) w
  refine ⟨_,empty,?_⟩
  simp only [scalarPair,deg,sum_empty,mul_zero,sum_const_zero,← sum_mul]
  exact mul_neg_of_neg_of_pos (lt_of_not_ge h) (by positivity)

