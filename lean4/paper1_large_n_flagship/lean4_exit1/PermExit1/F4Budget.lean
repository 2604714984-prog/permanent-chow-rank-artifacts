module

public import PermExit1.F4Complete

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_W
open Finset Module LinearMap PermExit1.F4_0
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def sumArm (a : ℕ → ℚ) : ℕ → ℚ
  | 0 | 1 => 0
  | j+2 => sumArm a j + a j

def Source (e j : ℕ) : Prop := ∃ k, e = j+2+2*k

def density (L : ι → Parent K n) (hn : 2 ≤ n) (D : Finset ι) (j : ℕ) : ℚ :=
  if hj : j ≤ n then (contactRank L hn D j hj : ℚ) / n.choose j else 0

def endCost (L : ι → Parent K n) (hn : 2 ≤ n) (D : Finset ι) (j : ℕ) (hj : j ≤ n) :=
  (kRank L hn D j hj : ℚ) / n.choose j

variable [CharZero K]

theorem baseCost (L : ι → Parent K n) (hn : 2 ≤ n) (D : Finset ι)
    (j : ℕ) (h : j ≤ 1) : endCost L hn D j (by omega) = 0 := by
  have hi : IP K n j (by omega) = ⊥ := by
    have he := ((diff (show j ≤ n by omega)).flip (target K n)).finrank_range_add_finrank_ker
    rw [(board_basis K n j (by omega)).2,Cbin] at he
    apply Submodule.finrank_eq_zero.mp
    unfold IP Ann
    suffices finrank K (Op K n j) = (n.choose j)^2 by omega
    interval_cases j
    · change finrank K (Hom K n 0) = _
      unfold Hom
      rw [MvPolynomial.homogeneousSubmodule_zero,Submodule.one_eq_span,
        finrank_span_singleton (by simp)]
      simp
    · change finrank K (Hom K n 1) = _
      rw [← (linear K n).finrank_eq,Module.finrank_pi]
      simp [Cell,pow_two]
  have he := k_add L hn D j (by omega)
  rw [hi,finrank_bot] at he
  rw [endCost,show kRank L hn D j (by omega) = 0 by omega]
  simp

theorem stepCost (f3 : DoubleShadow n) (L : ι → Parent K n) (n3 : 3 ≤ n)
    (D : Finset ι) (full : Full L n3 D) (j : ℕ) (hj : j+2 ≤ n) :
    let hn : 2 ≤ n := by omega
    let a := endCost L hn D j (by omega) + density L hn D j
    let b := endCost L hn D (j+2) hj
    a ≤ b ∧ (a = b → First L n3 D j hj) := by
  intro hn a b
  have iff : a ≤ b ↔ n.choose (j+2) * zRank L hn D j (by omega) ≤
      n.choose j * kRank L hn D (j+2) hj := by
    unfold a b endCost density
    rw [dite_eq_left (show j ≤ n by omega),← add_div,← Nat.cast_add,(balanceRanks _ _ _ _ _).1,
      div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : j ≤ n))
        (by exact_mod_cast Nat.choose_pos hj),mul_comm,mul_comm _ (n.choose j : ℚ)]
    exact_mod_cast Iff.rfl
  have eq (he : a = b) : n.choose (j+2) * zRank L hn D j (by omega) =
      n.choose j * kRank L hn D (j+2) hj := by
    unfold a b endCost density at he
    rw [dite_eq_left (show j ≤ n by omega),← add_div,← Nat.cast_add,(balanceRanks _ _ _ _ _).1,
      div_eq_div_iff (by exact_mod_cast (Nat.choose_pos (by omega : j ≤ n)).ne')
        (by exact_mod_cast (Nat.choose_pos hj).ne'),mul_comm,mul_comm _ (n.choose j : ℚ)] at he
    exact_mod_cast he
  constructor
  · apply iff.mpr
    let π := D.equivFin.symm
    rw [(totals _ _ _ _ _ π).1,(totals _ _ _ _ _ π).2,mul_sum,mul_sum]
    exact sum_le_sum fun t _ => (strictArrow f3 L n3 D full j hj π t).1
  · intro he π t
    have hh := eq he
    rw [(totals _ _ _ _ _ π).1,(totals _ _ _ _ _ π).2,mul_sum,mul_sum] at hh
    exact ((sum_eq_sum_iff_of_le (fun u _ => (strictArrow f3 L n3 D full j hj π u).1)).mp hh t
      (mem_univ t)).symm

theorem arm_bound (f3 : DoubleShadow n) (L : ι → Parent K n) (n3 : 3 ≤ n)
    (D : Finset ι) (full : Full L n3 D) (e : ℕ) (he : e ≤ n) :
    let a := sumArm (density L (by omega) D) e
    let b := endCost L (by omega) D e he
    a ≤ b ∧ (a = b → ∀ j, Source e j → ∀ hj : j+2 ≤ n, First L n3 D j hj) := by
  induction e using Nat.twoStepInduction with
  | zero => simp [sumArm,baseCost L _ D 0 (by omega),Source]; intros;omega
  | one => simp [sumArm,baseCost L _ D 1 (by omega),Source]; intros;omega
  | more e ih _ =>
    obtain ⟨ha,ea⟩ := ih (by omega)
    obtain ⟨hb,eb⟩ := stepCost f3 L n3 D full e he
    simp only [sumArm]
    refine ⟨by linarith,?_⟩
    rintro eq j ⟨k,hk⟩ hj
    cases k with
    | zero =>
      have h : j = e := by omega
      subst j
      exact eb (by linarith)
    | succ k => exact ea (by linarith) j ⟨k,by omega⟩ hj

end PermExit1.F4_W
