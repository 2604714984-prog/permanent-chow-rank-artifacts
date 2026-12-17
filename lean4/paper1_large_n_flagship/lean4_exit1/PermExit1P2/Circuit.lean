module

public import PermExit1P2.TreeBound

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

theorem circuitRate (L : Parent K n) (p : ℝ)
    (h : ∀ T, 0 < nullity L T ↔ T = univ) :
    bernOver univ p (dependentEvent L) = p^n := by
  unfold bernOver
  rw [sum_eq_single univ]
  · simp [dependentEvent,h]
  · intro S _ hs
    simp [dependentEvent,h,hs]
  · simp

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {x : ℝ}

theorem zeroHeadCircuit (A : LocalInput I L n2) (zero : A.B = 0)
    (h : ∀ T, 0 < nullity L T ↔ T = univ) :
    18*A.B < bernOver univ (1/256) (dependentEvent L) := by
  rw [zero,mul_zero,circuitRate L _ h]
  positivity

theorem shortRelationBound (a : SampleScale n x) (A : LocalInput I L n2)
    (laws : ColumnLaws I L) {T : Flags n} (ht : T.card ≤ n/4) (h : 0 < nullity L T) :
    bernOver univ (1/256) (dependentEvent L) ≤ 18*A.B := by
  exact (firstAlternative a A laws).resolve_left (fun g => h.ne (g T ht).symm)

theorem headToSampling (a : SampleScale n x) (laws : ColumnLaws I L)
    (small : A.B < power n (-1) 8) :
    (totalMean L ∅ ⌊sam*n⌋₊ = 0 ∨ bernOver univ (1/256) (dependentEvent L) ≤ 18*A.B) ∧
    totalMean L ∅ ⌊sam*n⌋₊ ≤ A.B*(n:ℝ)^(-100:ℤ) ∧
    (∀ S : Finset (Fin n), sam*S.card/2 ≤ dim (slotSpan L S)) ∧
    forcedMean L ∅ x ≤ a.error ∧
    ∀ R : Finset (Fin n), forcedMean L R x ≤ (x^R.card)⁻¹*a.error := by
  have y := raisedEncounter a laws small
  rcases firstAlternative a A laws with h|h
  · have p : 0 ≤ sam := by unfold sam;positivity
    have m : ⌊sam*n⌋₊ ≤ n/4 := by
      have d : 4*(⌊sam*n⌋₊:ℝ) ≤ n := by
        linarith [Nat.floor_le (by positivity : 0 ≤ sam*n),
          mul_le_mul_of_nonneg_right samQuarter (Nat.cast_nonneg (α:=ℝ) n)]
      have f : 4*⌊sam*n⌋₊ ≤ n := by exact_mod_cast d
      omega
    have z : totalMean L ∅ ⌊sam*n⌋₊ = 0 := by
      unfold totalMean fixedMean
      rw [sum_eq_zero,zero_div]
      intro T ht
      rw [empty_union,h T ((mem_powersetCard.mp ht).2.le.trans m)]
    exact ⟨Or.inl z,(fixedFromHeads a laws small).1,(fixedFromHeads a laws small).2,
      fixedAndForced a L y⟩
  exact ⟨Or.inr h,smallSampling a small h y⟩

