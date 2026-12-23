import PermExit1P2.Circuit
import PermExit1P2.GBoardPhysical
import PermExit1P2.SamplePlan

/-! Lemma 5, equation (3). Keep the intermediate power of the entrance loss
before using the numerical comparison with the final error. -/
noncomputable section
namespace Paper1
open Perm86.P2 Finset Filter
universe u

private theorem sampledLoss {K : Type u} [Field K] {n : ℕ}
    (L : Parent K n) {B : ℝ} (size : 1 ≤ ⌊sam*n⌋₊)
    (encounter : bernOver univ (1/256) (dependentEvent L) ≤ 18*B) :
    totalMean L ∅ ⌊sam*n⌋₊ ≤ 2*n*(18*B)^2000 := by
  let F := dependentEvent L
  have hp : (1:ℝ)/256 ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ind : ∀ T, F T = 0 ∨ F T = 1 := by
    intro T
    unfold F dependentEvent
    split <;> simp
  have mono : ∀ i T, F T ≤ F (insert i T) := by
    intro i T
    unfold F dependentEvent
    split
    · next h => rw [ite_eq_left (h.trans_le (nullityInsert _ _ _))]
    · split <;> norm_num
  have thin := (thinningPower univ F hp ind mono 2000).trans
    (pow_le_pow_left₀ (bernPositive univ hp.1 hp.2 (fun T => (depRange L T).1))
      encounter 2000)
  rw [thinningRate] at thin
  obtain ⟨ha,hb⟩ := doubleSam
  have mean : forcedMean L ∅ (2*sam) ≤ n * bernOver univ (2*sam) F := by
    have he : n * bernOver univ (2*sam) F =
        bernOver univ (2*sam) (fun T => n * F T) := by
      rw [bernOver, bernOver, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [he, bernForced, compl_empty]
    apply bernMono _ ha hb
    intro T _
    rw [empty_union]
    unfold F dependentEvent
    split
    · rw [mul_one]
      have h : T.card ≤ n := by simpa using card_le_univ T
      exact (sub_le_self _ (by unfold dim; positivity : 0 ≤ dim (slotSpan L T))).trans
        (by exact_mod_cast h)
    · next h => rw [mul_zero]; exact le_of_not_gt h
  have half := bernHalf (univ : Finset (Fin n)) ha hb ⌊sam*n⌋₊ (by
    rw [card_univ, Fintype.card_fin, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by unfold sam; positivity)) (by norm_num))
  rw [card_univ, Fintype.card_fin] at half
  have nn : 0 ≤ totalMean L ∅ ⌊sam*n⌋₊ :=
    div_nonneg (sum_nonneg fun _ _ => nullityNonneg _ _) (by positivity)
  have bound := (mul_le_mul_of_nonneg_right half nn).trans
    ((fixedLoss L ha hb size).trans (mean.trans
      (mul_le_mul_of_nonneg_left thin (Nat.cast_nonneg _))))
  rw [mul_assoc, ← div_le_iff₀' (by norm_num : (0:ℝ) < 2), div_eq_inv_mul]
  simpa only [one_div] using bound

/-- Both choices of endpoints are allowed. The sum in A.B counts equal
entrances twice. The zero-mean branch needs no Bernoulli bound. -/
theorem relativePrecisionAtEntrance :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n)
      (n2 : 2 ≤ n) (A : LocalInput (Ground.bridge K n) L n2),
      A.B < power n (-1) 8 →
        totalMean L ∅ ⌊sam*n⌋₊ ≤ 2*n*(18*A.B)^2000 ∧
        2*n*(18*A.B)^2000 ≤ A.B*(n:ℝ)^(-100:ℤ) ∧
        ∀ S : Finset (Fin n), sam*S.card/2 ≤ dim (slotSpan L S) := by
  obtain ⟨_,_,N,hN⟩ := sampleUniform (x := 1/4) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop N] with n hn K _ _ L n2 A small
  obtain ⟨a,_⟩ := hN n hn
  have h := headToSampling a (Ground.columns L n2) small
  refine ⟨?_, a.sample.2 _ ⟨A.headNonneg,small.le⟩, h.2.2.1⟩
  rcases h.1 with zero | encounter
  · rw [zero]
    exact mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by norm_num) A.headNonneg) _)
  · exact sampledLoss L a.sample.1 encounter

end Paper1
