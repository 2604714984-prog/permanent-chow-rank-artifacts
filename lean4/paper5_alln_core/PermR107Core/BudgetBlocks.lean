module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Sym.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PermR107Core
open Finset Module

/-- Multiplicity of an outside choice. In particular j < t has multiplicity zero. -/
def outside (n a j t : ℕ) : ℕ := if t ≤ j then (n-a).choose (j-t) else 0

def blockCap (a r t : ℕ) := min (a.choose t) ((r+t-1).choose t)

def blockDiscount (n a r e : ℕ) : ℝ :=
  (∑ t ∈ range (a+1), (outside n a e t : ℝ) *
    max ((a.choose t : ℝ) - blockCap a r t - blockCap a r (a-t)) 0) / n.choose e

theorem block_count {n a : ℕ} (ha : a ≤ n) (j : ℕ) :
    (∑ t ∈ range (a+1), outside n a j t * a.choose t) = n.choose j := by
  conv_rhs =>
    rw [← Nat.add_sub_of_le ha, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h : (∑ t ∈ range (j+1), outside n a j t * a.choose t) =
      ∑ t ∈ range (j+1), a.choose t * (n-a).choose (j-t) := by
    refine sum_congr rfl fun t ht => ?_
    rw [outside, ite_eq_left (mem_range_succ_iff.mp ht), mul_comm]
  rw [← h]
  rcases le_total a j with h'|h'
  · refine sum_subset (range_mono (by omega)) (fun t ht hta => ?_)
    rw [mem_range] at hta
    rw [Nat.choose_eq_zero_of_lt (show a < t by omega), mul_zero]
  · symm
    refine sum_subset (range_mono (by omega)) (fun t ht htj => ?_)
    rw [mem_range] at htj
    rw [outside, ite_eq_right (show ¬ t ≤ j by omega), zero_mul]

/-- A block of b outside choices has at most choose(a,t)*b coordinates.
The other bound uses only the actual factorization through symmetric monomials
on the r-dimensional span. No independence of these monomials is required. -/
theorem projected_block_cap {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {a r t b : ℕ}
    (f : X →ₗ[K] (Fin b × Sym (Fin r) t → K))
    (g : (Fin b × Sym (Fin r) t → K) →ₗ[K] (Fin b × Fin (a.choose t) → K)) :
    finrank K (LinearMap.range (g.comp f)) ≤ b * blockCap a r t := by
  rw [blockCap, mul_min]
  refine le_min ?_ ?_
  · simpa [finrank_pi] using (LinearMap.range (g.comp f)).finrank_le
  · have h := (Submodule.finrank_mono (LinearMap.range_comp_le_range f g)).trans
      g.finrank_range_le
    simpa [finrank_pi, Sym.card_sym_eq_choose] using h

/-- Lemma 2. L and R are complementary projection dimensions, X is the
layer dimension. The envelope permits either full blocks or both images,
independently, and P is the raw endpoint numerator. -/
theorem blockwise_lowrank_envelope {n a r j e : ℕ}
    (ha : a ≤ n) (hj : j ≤ n) (he : e ≤ n)
    (L R : ℕ → ℕ) (Z : ℕ → ℕ) (V X P : ℕ)
    (hL : ∀ t ≤ a, L t ≤ outside n a e t * blockCap a r t)
    (hR : ∀ t ≤ a, R t ≤ outside n a e t * blockCap a r (a-t))
    (hZ : ∀ t ≤ a, Z t ≤ outside n a j t * blockCap a r t)
    (hX : X ≤ ∑ t ∈ range (a+1), Z t) (hV : V ≤ X)
    (henv : ∀ useAmbient : ℕ → Bool, P ≤ ∑ t ∈ range (a+1),
      if useAmbient t then outside n a e t * a.choose t else L t + R t) :
    (P : ℝ) / n.choose e ≤ 1 - blockDiscount n a r e ∧
    (V : ℝ) / n.choose j ≤ X / (n.choose j : ℝ) ∧
    (X : ℝ) / n.choose j ≤
      (∑ t ∈ range (a+1), (outside n a j t : ℝ) * blockCap a r t) / n.choose j := by
  have hce : (0:ℝ) < n.choose e := by exact_mod_cast Nat.choose_pos he
  have hcj : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  refine ⟨?_, div_le_div_of_nonneg_right (by exact_mod_cast hV) hcj.le,
    div_le_div_of_nonneg_right ?_ hcj.le⟩
  · unfold blockDiscount
    rw [le_sub_iff_add_le, ← add_div, div_le_one hce]
    let use := fun t => decide (a.choose t ≤ blockCap a r t + blockCap a r (a-t))
    refine (add_le_add_left (Nat.cast_le.mpr (henv use)) _).trans ?_
    rw [Nat.cast_sum, ← sum_add_distrib]
    conv_rhs => rw [← block_count ha e, Nat.cast_sum]
    refine sum_le_sum fun t ht => ?_
    have ht' := mem_range_succ_iff.mp ht
    by_cases hh : a.choose t ≤ blockCap a r t + blockCap a r (a-t)
    · have hh' : (a.choose t : ℝ) ≤ blockCap a r t + (blockCap a r (a-t) : ℝ) := by
        exact_mod_cast hh
      simp [use, hh, max_eq_right (show (a.choose t : ℝ) -
        blockCap a r t - blockCap a r (a-t) ≤ 0 by linarith)]
    · have hh' : (blockCap a r t : ℝ) + blockCap a r (a-t) < a.choose t := by
        exact_mod_cast lt_of_not_ge hh
      simp only [use, decide_eq_true_eq, ite_eq_right hh, Nat.cast_add, Nat.cast_mul,
        max_eq_left (show (0:ℝ) ≤ (a.choose t : ℝ) -
          blockCap a r t - blockCap a r (a-t) by linarith)]
      have hl : (L t : ℝ) ≤ (outside n a e t : ℝ) * blockCap a r t := by
        exact_mod_cast hL t ht'
      have hr : (R t : ℝ) ≤ (outside n a e t : ℝ) * blockCap a r (a-t) := by
        exact_mod_cast hR t ht'
      linarith
  · have h := hX.trans (sum_le_sum fun t ht => hZ t (mem_range_succ_iff.mp ht))
    exact_mod_cast h

end PermR107Core
