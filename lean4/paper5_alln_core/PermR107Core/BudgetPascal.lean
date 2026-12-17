module
public import PermR107Core.BudgetBlocks
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace PermR107Core
open Finset

def SublevelInterval (m : ℕ) (c : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∀ u q v, u ≤ q → q ≤ v → v ≤ m → c u ≤ γ → c v ≤ γ → c q ≤ γ

def pascalStep (m : ℕ) (c : ℕ → ℝ) (q : ℕ) :=
  (q:ℝ) / (m+1) * c (q-1) + ((m:ℝ)+1-q) / (m+1) * c q

theorem pascal_has_parent {m q : ℕ} {c : ℕ → ℝ} {γ : ℝ}
    (hq : q ≤ m+1) (hc : pascalStep m c q ≤ γ) :
    ∃ i ≤ m, q-1 ≤ i ∧ i ≤ q ∧ c i ≤ γ := by
  have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
  unfold pascalStep at hc
  by_cases h : q = 0
  · subst q
    exact ⟨0,by omega,by omega,by omega,by simpa [div_self hm.ne'] using hc⟩
  by_cases h' : q = m+1
  · subst q
    exact ⟨m,by omega,by omega,by omega,by simpa [div_self hm.ne'] using hc⟩
  by_cases hh : c (q-1) ≤ γ
  · exact ⟨q-1,by omega,by omega,by omega,hh⟩
  refine ⟨q,by omega,by omega,by omega,?_⟩
  have hq' : (q:ℝ) < (m:ℝ)+1 := by exact_mod_cast (show q < m+1 by omega)
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  by_contra! hd
  have he : (q:ℝ) / (m+1) * γ + ((m:ℝ)+1-q)/(m+1) * γ = γ := by field_simp; ring
  have hl := mul_lt_mul_of_pos_left (lt_of_not_ge hh) (div_pos hq0 hm)
  have hr := mul_lt_mul_of_pos_left hd (div_pos (sub_pos.mpr hq') hm)
  linarith

/-- Adjacent convex mixtures preserve a closed integer sublevel interval,
including the cases where it is empty or a singleton. -/
theorem pascal_sublevel_interval {m : ℕ} {c : ℕ → ℝ} {γ : ℝ}
    (h : SublevelInterval m c γ) : SublevelInterval (m+1) (pascalStep m c) γ := by
  intro u q v hu hv hm hu' hv'
  rcases hu.eq_or_lt with he|he
  · exact he ▸ hu'
  rcases hv.eq_or_lt with he'|he'
  · exact he' ▸ hv'
  obtain ⟨i,hi,hi₀,hi₁,hci⟩ := pascal_has_parent (show u ≤ m+1 by omega) hu'
  obtain ⟨j,hj,hj₀,hj₁,hcj⟩ := pascal_has_parent hm hv'
  have hq : (q:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show q ≤ m+1 by omega)
  have hm' : (0:ℝ) < (m:ℝ)+1 := by positivity
  unfold pascalStep
  calc
    _ ≤ (q:ℝ) / (m+1) * γ + ((m:ℝ)+1-q)/(m+1) * γ := add_le_add
      (mul_le_mul_of_nonneg_left (h i (q-1) j (by omega) (by omega) hj hci hcj) (by positivity))
      (mul_le_mul_of_nonneg_left (h i q j (by omega) (by omega) hj hci hcj)
        (div_nonneg (sub_nonneg.mpr hq) hm'.le))
    _ = _ := by field_simp; ring

def rawCap (a r u : ℕ) : ℝ := ((a-u+r-1).choose (a-u) : ℝ) / a.choose u

theorem rawCap_ratio {a r u : ℕ} (hr : 1 ≤ r) (hu : u < a) :
    rawCap a r (u+1) * (↑(a-u+r-1) : ℝ) = rawCap a r u * (u+1) := by
  have e := Nat.add_one_mul_choose_eq (a-(u+1)+r-1) (a-(u+1))
  rw [show a-(u+1)+r-1+1 = a-u+r-1 by omega, show a-(u+1)+1 = a-u by omega] at e
  have e' : (↑(a-u+r-1) : ℝ) * (↑((a-(u+1)+r-1).choose (a-(u+1))) : ℝ) =
      ((a-u+r-1).choose (a-u) : ℝ) * ↑(a-u) := by exact_mod_cast e
  have e'' : (a.choose (u+1) : ℝ) * (u+1) = (a.choose u : ℝ) * ↑(a-u) := by
    exact_mod_cast Nat.choose_succ_right_eq a u
  have h₁ : (0:ℝ) < a.choose u := by exact_mod_cast Nat.choose_pos hu.le
  have h₂ : (0:ℝ) < a.choose (u+1) := by exact_mod_cast Nat.choose_pos hu
  unfold rawCap
  field_simp
  linear_combination (a.choose u : ℝ) * e' - ((a-u+r-1).choose (a-u) : ℝ) * e''

theorem initial_sublevel_interval (a r : ℕ) (hr : 1 ≤ r) (γ : ℝ) :
    SublevelInterval a (fun i => min 1 (rawCap a r i)) γ := by
  intro u q v hu hv hm hu' hv'
  have hstep (i : ℕ) (hi : i < a) := rawCap_ratio hr hi
  by_cases hq : 2*q ≤ a+r-1
  · have hdown (i : ℕ) (hi : i < q) : rawCap a r (i+1) ≤ rawCap a r i := by
      have hi' : i < a := by omega
      have hh : (i:ℝ)+1 ≤ ↑(a-i+r-1) := by exact_mod_cast (show i+1 ≤ a-i+r-1 by omega)
      have hn : 0 ≤ rawCap a r i := by unfold rawCap; positivity
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < ↑(a-i+r-1) by
        exact_mod_cast (show 0 < a-i+r-1 by omega))
      rw [hstep i hi']
      exact mul_le_mul_of_nonneg_left hh hn
    have hb : ∀ j, u ≤ j → j ≤ q → rawCap a r j ≤ rawCap a r u := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ i hi ih => intro hi'; exact (hdown i (by omega)).trans (ih (by omega))
    exact (min_le_min_left _ (hb q hu le_rfl)).trans hu'
  · have hup (i : ℕ) (hi : q ≤ i) (hi' : i < a) : rawCap a r i ≤ rawCap a r (i+1) := by
      have hh : (↑(a-i+r-1) : ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast (show a-i+r-1 ≤ i+1 by omega)
      have hn : 0 ≤ rawCap a r (i+1) := by unfold rawCap; positivity
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < (i:ℝ)+1 by positivity)
      rw [← hstep i hi']
      exact mul_le_mul_of_nonneg_left hh hn
    have hb : ∀ j, q ≤ j → j ≤ a → rawCap a r q ≤ rawCap a r j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ i hi ih => intro hi'; exact (ih (by omega)).trans (hup i hi (by omega))
    exact (min_le_min_left _ (hb v hv hm)).trans hv'

end PermR107Core

namespace PermR107Core
open Finset

/-- Unselected-degree form of the layer capacity numerator. -/
def capNumerator (m a r q : ℕ) : ℝ :=
  ∑ u ∈ range (a+1), (outside m a q u : ℝ) * blockCap a r (a-u)

def capRatio (m a r q : ℕ) := capNumerator m a r q / (m.choose q : ℝ)

theorem cap_complement {m a q : ℕ} (h : a ≤ m) (hq : q ≤ m) (r : ℕ) :
    capRatio m a r q =
      (∑ t ∈ range (a+1), (outside m a (m-q) t : ℝ) * blockCap a r t) /
        (m.choose (m-q) : ℝ) := by
  unfold capRatio capNumerator
  rw [Nat.choose_symm hq, ← sum_range_reflect
    (fun t => (outside m a (m-q) t : ℝ) * blockCap a r t) (a+1), Nat.add_sub_cancel]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_range_succ_iff.mp ht
  suffices outside m a q t = outside m a (m-q) (a-t) by rw [this]
  unfold outside
  by_cases h₁ : t ≤ q
  · rw [ite_eq_left h₁]
    by_cases h₂ : a-t ≤ m-q
    · rw [ite_eq_left h₂]
      exact Nat.choose_symm_of_eq_add (by omega)
    · rw [ite_eq_right h₂, Nat.choose_eq_zero_of_lt (show m-a < q-t by omega)]
  · rw [ite_eq_right h₁, ite_eq_left (show a-t ≤ m-q by omega),
      Nat.choose_eq_zero_of_lt (show m-a < m-q-(a-t) by omega)]

theorem capRatio_init (a r : ℕ) {q : ℕ} (hq : q ≤ a) :
    capRatio a a r q = min 1 (rawCap a r q) := by
  unfold capRatio capNumerator
  rw [sum_eq_single q]
  · have hq' : (0:ℝ) < a.choose q := by exact_mod_cast Nat.choose_pos hq
    rw [outside, ite_eq_left le_rfl, Nat.sub_self, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, one_mul, blockCap, Nat.choose_symm hq, Nat.cast_min,
      ← min_div_div_right hq'.le, div_self hq'.ne', add_comm r]
    rfl
  · intro i hi hne
    have hz : outside a a q i = 0 := by
      unfold outside
      split
      · exact Nat.choose_eq_zero_of_lt (by omega)
      · rfl
    rw [hz, Nat.cast_zero,zero_mul]
  · intro h
    exact False.elim (h (mem_range_succ_iff.mpr hq))

theorem capRatio_mul {a m : ℕ} (ha : a ≤ m) (r q : ℕ) :
    (m.choose q : ℝ) * capRatio m a r q = capNumerator m a r q := by
  by_cases hq : q ≤ m
  · have hpos : (0:ℝ) < m.choose q := by exact_mod_cast Nat.choose_pos hq
    unfold capRatio
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hq), Nat.cast_zero, zero_mul]
    symm
    refine sum_eq_zero (fun i hi => ?_)
    have hi' := mem_range_succ_iff.mp hi
    rw [outside, ite_eq_left (show i ≤ q by omega),
      Nat.choose_eq_zero_of_lt (show m-a < q-i by omega), Nat.cast_zero, zero_mul]

theorem capNumerator_pascal {a m : ℕ} (ha : a ≤ m) (r q : ℕ) :
    capNumerator (m+1) a r (q+1) = capNumerator m a r q + capNumerator m a r (q+1) := by
  unfold capNumerator
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : outside (m+1) a (q+1) i = outside m a q i + outside m a (q+1) i := by
    unfold outside
    rw [show m+1-a=m-a+1 by omega]
    by_cases hi : i ≤ q
    · rw [ite_eq_left hi, ite_eq_left (show i ≤ q+1 by omega), ite_eq_left (show i ≤ q+1 by omega),
        show q+1-i=q-i+1 by omega, Nat.choose_succ_succ']
    · by_cases hi' : i = q+1
      · subst i; simp
      · simp [show ¬i ≤ q by omega, show ¬i ≤ q+1 by omega]
  rw [he, Nat.cast_add, add_mul]

theorem capRatio_pascal {a m : ℕ} (ha : a ≤ m) (r : ℕ) {q : ℕ} (hq : q ≤ m+1) :
    capRatio (m+1) a r q = pascalStep m (capRatio m a r) q := by
  have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
  cases q with
  | zero =>
    have h : capNumerator (m+1) a r 0 = capNumerator m a r 0 := by
      refine sum_congr rfl fun i _ => ?_
      simp [outside]
    simp [capRatio,pascalStep,h,div_self hm.ne']
  | succ q =>
    have hpos : (0:ℝ) < (m+1).choose (q+1) := by exact_mod_cast Nat.choose_pos hq
    have h₁ : ((m:ℝ)+1) * (m.choose q : ℝ) =
        ((m+1).choose (q+1) : ℝ) * (q+1) := by exact_mod_cast Nat.add_one_mul_choose_eq m q
    have h₂ : (m.choose (q+1) : ℝ) * ((m:ℝ)+1) =
        ((m+1).choose (q+1) : ℝ) * ((m:ℝ)+1-(q+1)) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq m (q+1))
      simpa only [Nat.cast_mul,Nat.cast_sub hq,Nat.cast_add,Nat.cast_one] using h
    unfold pascalStep
    rw [Nat.succ_sub_one,Nat.cast_succ]
    apply mul_left_cancel₀ hpos.ne'
    rw [capRatio_mul (by omega),capNumerator_pascal ha, ← capRatio_mul ha, ← capRatio_mul ha]
    field_simp
    linear_combination capRatio m a r q * h₁ + capRatio m a r (q+1) * h₂

/-- The closed-form binomial expression itself is quasiconvex in the
unselected degree. The two boundary values certify every interior value. -/
theorem capRatio_interval {m a r : ℕ} (ha : a ≤ m) (hr : 1 ≤ r) (γ : ℝ) :
    SublevelInterval m (capRatio m a r) γ := by
  induction m, ha using Nat.le_induction with
  | base =>
    intro u q v hu hv hm h₁ h₂
    rw [capRatio_init a r (by omega)] at h₁ h₂ ⊢
    exact initial_sublevel_interval a r hr γ u q v hu hv hm h₁ h₂
  | succ m ha ih =>
    intro u q v hu hv hm h₁ h₂
    rw [capRatio_pascal ha r (by omega)] at h₁ h₂ ⊢
    exact pascal_sublevel_interval ih u q v hu hv hm h₁ h₂

theorem capRatio_mono_rank {m a r R q : ℕ} (hr : r ≤ R) :
    capRatio m a r q ≤ capRatio m a R q := by
  unfold capRatio capNumerator
  refine div_le_div_of_nonneg_right (sum_le_sum (fun u _ => ?_)) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Nat.cast_le.mpr (min_le_min_left _ (Nat.choose_le_choose _ (by omega)))

/-- Lemma 3(a), for any two boundary layers. The floor choices in the paper
are one instance. A nonempty subset of nonzero slots has positive rank. -/
theorem defect_rank_boundary {n a r lo hi q : ℕ} {γ x f : ℝ} (ha : a ≤ n)
    (hlo : lo ≤ q) (hhi : q ≤ hi) (hhn : hi ≤ n) (hr : 1 ≤ r)
    (hcap : x ≤ capRatio n a r q) (hx : γ < x)
    (hcheck : 1 ≤ ⌈f⌉₊-1 → capRatio n a (⌈f⌉₊-1) lo ≤ γ ∧
      capRatio n a (⌈f⌉₊-1) hi ≤ γ) :
    f ≤ r := by
  by_contra! h
  have hle : r ≤ ⌈f⌉₊-1 := by have := Nat.lt_ceil.mpr h; omega
  obtain ⟨h₁,h₂⟩ := hcheck (by omega)
  exact (not_le_of_gt hx) (hcap.trans ((capRatio_mono_rank hle).trans
    (capRatio_interval ha (by omega) γ lo q hi hlo hhi hhn h₁ h₂)))

end PermR107Core
