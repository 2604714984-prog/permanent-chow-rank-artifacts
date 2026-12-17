module

public import PermExit1P2.Bernoulli

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

universe u
variable {K : Type u} [Field K] {n : ℕ}

theorem forceCost (L : Parent K n) (S : Finset (Fin n)) {p : ℝ}
    (hp : 0 < p) (hu : p ≤ 1) :
    forcedMean L S p ≤ (p^S.card)⁻¹ * forcedMean L ∅ p := by
  classical
  have hq := sub_nonneg.mpr hu
  rw [bernForced, ← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  have f : Set.InjOn (fun T => S ∪ T) (↑Sᶜ.powerset : Set (Finset (Fin n))) := by
    intro X hx Y hy e
    have a := mem_powerset.mp hx
    have b := mem_powerset.mp hy
    dsimp only at e
    ext i
    have g : i ∈ S ∪ X ↔ i ∈ S ∪ Y := by rw [e]
    by_cases h : i ∈ S
    · exact ⟨fun hi => (mem_compl.mp (a hi) h).elim, fun hi => (mem_compl.mp (b hi) h).elim⟩
    · simpa [h] using g
  unfold forcedMean
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (Sᶜ.powerset.image (fun T => S ∪ T)))
    (fun i _ _ => mul_nonneg (by unfold bernWeight;positivity) (nullityNonneg L (∅ ∪ i))))
  rw [sum_image f, bernOver,sum_mul]
  apply sum_le_sum
  intro T ht
  have d : Disjoint S T := disjoint_left.mpr fun _ h hi => mem_compl.mp (mem_powerset.mp ht hi) h
  rw [empty_union,bernWeight,card_union_of_disjoint d,pow_add,card_compl,Fintype.card_fin,
    Nat.sub_sub]
  exact le_of_eq (by ring)

theorem sampleForced {x : ℝ} (a : SampleScale n x) (L : Parent K n)
    (mean : forcedMean L ∅ x ≤ a.error) (Q : Finset (Fin n)) :
    forcedMean L Q x ≤ (x^Q.card)⁻¹*a.error := by
  obtain ⟨h,h₁,h₂,h₃,h₄,_⟩ := a.order
  exact (forceCost L Q h (by linarith)).trans (mul_le_mul_of_nonneg_left mean (by positivity))

theorem conditionalBernoulli {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (p : ℝ) (f : Finset (Fin n) → ℝ) (hf : ∀ T ⊆ S, f (insert i T) = f T) :
    bernOver (insert i S) p (fun U => if i ∈ U then f U else 0) = p*bernOver S p f ∧
    bernOver (insert i S) p (fun U => if i ∈ U then 0 else f U) = (1-p)*bernOver S p f := by
  have e : bernOver S p (fun U => if i ∈ U then f U else 0) = 0 := by
    apply sum_eq_zero
    intro T ht
    have h : i ∉ T := fun g => hi (mem_powerset.mp ht g)
    simp [h]
  have a : bernOver S p (fun U => if i ∈ U then 0 else f U) = bernOver S p f := by
    apply sum_congr rfl
    intro T ht
    have h : i ∉ T := fun g => hi (mem_powerset.mp ht g)
    simp [h]
  have d : bernOver S p (fun T => f (insert i T)) = bernOver S p f := by
    apply sum_congr rfl
    intro T ht
    dsimp only
    rw [hf T (mem_powerset.mp ht)]
  constructor
  · rw [bernInsert hi,e];simp [d]
  · rw [bernInsert hi,a];simp [bernOver]
