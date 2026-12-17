module
public import PermR107Core.JacobiRoots
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace PermR107Core.Jacobi

variable {ι : Type*} [Fintype ι] {a v h κ R u b c : ℝ} {p x : ι → ℝ}

def value (a : ℝ) (p x : ι → ℝ) := ∑ i, p i * max (x i - a) 0 ^ 2

structure Feasible (v κ R : ℝ) (p x : ι → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1
  mean : ∑ i, p i * x i = 0
  second : ∑ i, p i * x i ^ 2 = v
  third : ∑ i, p i * x i ^ 3 ≤ κ * v
  fourth : ∑ i, p i * x i ^ 4 - v ^ 2 ≤ R

structure ExactLaw (v h R : ℝ) (p x : ι → ℝ) : Prop where
  pos : ∀ i, 0 < p i
  distinct : Function.Injective x
  mass : ∑ i, p i = 1
  mean : ∑ i, p i * x i = 0
  second : ∑ i, p i * x i ^ 2 = v
  third : ∑ i, p i * x i ^ 3 = h * v
  fourth : ∑ i, p i * x i ^ 4 - v ^ 2 = R

theorem ExactLaw.feasible (H : ExactLaw v h R p x) (hv : 0 < v) (hh : h ≤ κ) :
    Feasible v κ R p x :=
  ⟨fun i => (H.pos i).le, H.mass, H.mean, H.second,
    H.third.le.trans (mul_le_mul_of_nonneg_right hh hv.le), H.fourth.le⟩

/-- A proof of optimality consists either of a rigid boundary law or a quadratic
    tangent with complementary slackness and contact at every atom. -/
def Certificate (a v κ R h : ℝ) (_p x : ι → ℝ) : Prop :=
  (delta v R h = 0 ∧ h ≤ 0 ∧ h = min κ (√(R/v))) ∨
  ∃ u b c : ℝ, 0 ≤ b ∧ 0 < 2*(u+b) ∧ c = a*(2*(u+b))-u^2 ∧
    (b = 0 ∨ h = min κ (√(R/v))) ∧
    ∀ i, (x i ^ 2 + 2*b*x i - c)^2 = max (x i - a) 0 ^ 2 * (2*(u+b))^2

/-- The value is an upper bound for every finitely supported law and is attained
    on exactly n distinct atoms of positive mass, with the indicated moments. -/
structure Sharp (a v κ R T h : ℝ) (n : ℕ) : Prop where
  upper : ∀ {ι : Type} [Fintype ι] (p x : ι → ℝ), Feasible v κ R p x → value a p x ≤ T
  admissible : h ≤ κ
  attained : ∃ p x : Fin n → ℝ, ExactLaw v h R p x ∧ value a p x = T ∧ Certificate a v κ R h p x

theorem Feasible.residual (H : Feasible v κ R p x) (h : ℝ) :
    ∑ i, p i * (F v h (x i))^2 =
      (∑ i, p i * x i ^ 4) - v^2 + h^2 * v - 2 * h * (∑ i, p i * x i ^ 3) := by
  have he (i) : F v h (x i) = x i ^ 2 + 2 * (-h / 2) * x i - v := by unfold F; ring
  simp_rw [he]
  rw [quadratic_moments p x H.mass H.mean H.second]
  ring

theorem Feasible.lower_skew (H : Feasible v κ R p x) (hv : 0 < v) :
    -√(R/v) ≤ κ := by
  by_cases hk : 0 ≤ κ
  · exact le_trans (neg_nonpos.mpr (Real.sqrt_nonneg _)) hk
  have hq : 0 ≤ ∑ i, p i * (F v κ (x i))^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (H.pos i) (sq_nonneg _)
  rw [H.residual] at hq
  rw [neg_le, Real.le_sqrt' (neg_pos.mpr (not_le.mp hk)), le_div_iff₀ hv]
  nlinarith [H.fourth, mul_le_mul_of_nonneg_left H.third (neg_nonneg.mpr (le_of_not_ge hk))]

theorem Feasible.upper_skew (H : Feasible v κ R p x) (hv : 0 < v) :
    ∑ i, p i * x i ^ 3 ≤ √(R/v) * v := by
  let t := (∑ i, p i * x i ^ 3) / v
  have ht : t * v = ∑ i, p i * x i ^ 3 := div_mul_cancel₀ _ hv.ne'
  have hq : 0 ≤ ∑ i, p i * (F v t (x i))^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (H.pos i) (sq_nonneg _)
  rw [H.residual, ← ht] at hq
  have ht' : t ≤ √(R/v) := by
    rcases le_or_gt t 0 with h|h
    · exact h.trans (Real.sqrt_nonneg _)
    rw [Real.le_sqrt' h, le_div_iff₀ hv]
    nlinarith [H.fourth]
  rw [← ht]
  exact mul_le_mul_of_nonneg_right ht' hv.le

/-- Complementary slackness transfers a saturating exact law to an upper bound. -/
theorem exact_tangent_optimum {ι' : Type*} [Fintype ι'] {q y : ι' → ℝ}
    (H : ExactLaw v h R p x) (H' : Feasible v κ R q y)
    (hb : 0 ≤ b) (hd : 0 < 2*(u+b)) (hc : c = a*(2*(u+b))-u^2)
    (hcomp : b = 0 ∨ ∑ i, q i * y i ^ 3 ≤ h*v)
    (hsat : ∀ i, (x i ^ 2 + 2*b*x i - c)^2 = max (x i - a) 0 ^ 2 * (2*(u+b))^2) :
    value a q y ≤ value a p x := by
  unfold value
  apply (tangent_expectation q y H'.pos hd hc).trans
  rw [div_le_iff₀ (sq_pos_of_pos hd), Finset.sum_mul]
  simp_rw [mul_assoc (p _) _ ((2*(u+b))^2), ← hsat]
  rw [quadratic_moments q y H'.mass H'.mean H'.second,
      quadratic_moments p x H.mass H.mean H.second, H.third]
  have h3 : 4*b * (∑ i, q i * y i ^ 3) ≤ 4*b * (h*v) := by
    rcases hcomp with rfl|h3
    · simp
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  linarith only [h3, H'.fourth, H.fourth]

theorem upper_contact (hau : a < u) (hc : c = a*(2*(u+b))-u^2) :
    (u ^ 2 + 2*b*u - c)^2 = max (u - a) 0 ^ 2 * (2*(u+b))^2 := by
  rw [max_eq_left (sub_nonneg.mpr hau.le), hc]
  ring

theorem lower_contact {x : ℝ} (hxa : x < a) (hz : x^2 + 2*b*x - c = 0) :
    (x ^ 2 + 2*b*x - c)^2 = max (x - a) 0 ^ 2 * (2*(u+b))^2 := by
  rw [max_eq_right (sub_nonpos.mpr hxa.le), hz]
  ring

end PermR107Core.Jacobi
