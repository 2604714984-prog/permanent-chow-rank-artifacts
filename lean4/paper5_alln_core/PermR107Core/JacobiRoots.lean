module
public import PermR107Core.Tangent
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace PermR107Core.Jacobi

def F (v h u : ℝ) := u ^ 2 - h * u - v
def B (a v u : ℝ) := u ^ 2 - 2 * a * u + v
def L (v h : ℝ) := (h + √(h ^ 2 + 4 * v)) / 2
def delta (v R h : ℝ) := R - h ^ 2 * v
def slope (a v h u : ℝ) := (u * B a v u - h * v) / (2 * (v + a * u))

variable {a v h u x y m R d : ℝ}

theorem L_pos (hv : 0 < v) (h : ℝ) : 0 < L v h := by
  have hs := Real.sq_sqrt (show 0 ≤ h ^ 2 + 4 * v by positivity)
  have ht := Real.sqrt_nonneg (h ^ 2 + 4 * v)
  have : -h < √(h ^ 2 + 4 * v) := lt_of_pow_lt_pow_left₀ 2 ht (by nlinarith)
  unfold L
  linarith

theorem F_L (hv : 0 < v) (h : ℝ) : F v h (L v h) = 0 := by
  unfold F L
  nlinarith [Real.sq_sqrt (show 0 ≤ h ^ 2 + 4 * v by positivity)]

theorem F_factor (hv : 0 < v) (h x : ℝ) :
    F v h x = (x - L v h) * (x + (L v h - h)) := by
  have := F_L hv h
  unfold F at *
  linarith

theorem L_sub_pos (hv : 0 < v) (h : ℝ) : 0 < L v h - h := by
  have := F_L hv h
  unfold F at this
  apply (mul_pos_iff_of_pos_left (L_pos hv h)).mp
  nlinarith

theorem F_pos_iff (hv : 0 < v) (hx : 0 < x) : 0 < F v h x ↔ L v h < x := by
  rw [F_factor hv, mul_pos_iff_of_pos_right (add_pos hx (L_sub_pos hv h)), sub_pos]

theorem B_at_a (a v h : ℝ) : B a v a + a * h = -F v h a := by unfold B F; ring

/-- The two equations use the same comparison polynomial with m = a or m = 0. -/
def gap (a v h d m x : ℝ) :=
  v * F v h x * (B a v x + a * h) - d * (v + m * x)

theorem gap_right (_ha : 0 < a) (hv : 0 < v) (hm : 0 ≤ m)
    (hd : 0 < d) (h : ℝ) :
    ∃ x, max a (L v h) < x ∧ 0 < gap a v h d m x := by
  obtain ⟨x, hleft, hx1, hlarge, hbig⟩ : ∃ x, max a (L v h) < x ∧
      1 < x ∧ h + v + 1 < x ∧ 2 * a + d + d*m/v + |a*h| < x := by
    obtain ⟨x, hx⟩ := exists_gt (max (max a (L v h)) (max 1
      (max (h + v + 1) (2 * a + d + d*m/v + |a*h|))))
    exact ⟨x, by simpa only [max_lt_iff] using hx⟩
  have hx : 0 < x := by linarith
  have hf : x < F v h x := by
    unfold F
    nlinarith [mul_pos hx (sub_pos.mpr hlarge)]
  have hc : d + d*m/v < B a v x + a * h := by
    have hxa : 0 < x - 2 * a := by
      linarith [abs_nonneg (a*h), show 0 ≤ d*m/v by positivity]
    unfold B
    nlinarith [neg_le_abs (a*h), mul_pos hxa (sub_pos.mpr hx1)]
  have hcmp := mul_lt_mul_of_pos_left hc (mul_pos hv hx)
  have ht : v * x * (d + d*m/v) = v*x*d + x*d*m := by field_simp
  rw [ht] at hcmp
  have hx' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hf hv)
    (show 0 < B a v x + a * h by exact lt_trans (by positivity) hc)
  refine ⟨x, hleft, ?_⟩
  unfold gap
  nlinarith [mul_pos (mul_pos hv hd) (sub_pos.mpr hx1)]

theorem gap_past_root (ha : 0 < a) (hv : 0 < v) (hm : 0 ≤ m)
    (hx : max a (L v h) < x) (hc : 0 < B a v x + a * h)
    (he : gap a v h d m x = 0) (hxy : x < y) :
    0 < gap a v h d m y := by
  obtain ⟨hax, hlx⟩ := max_lt_iff.mp hx
  have hx0 := ha.trans hax
  have hy0 := hx0.trans hxy
  have hf := (F_pos_iff hv hx0).mpr hlx
  have hfy := (F_pos_iff hv hy0).mpr (hlx.trans hxy)
  have hxh : 0 < x - h := by linarith [L_sub_pos hv h]
  have hB : B a v x < B a v y := by unfold B; nlinarith
  have h1 : F v h x * (v + m*y) < F v h y * (v + m*x) := by
    have hi := mul_pos (sub_pos.mpr hxy)
      (show 0 < v * ((x-h) + y) + m * (x*y + v) by positivity)
    unfold F
    linarith only [hi]
  have h2 := mul_lt_mul_of_pos_left h1 (mul_pos hv hc)
  have h3 := mul_lt_mul_of_pos_left hB
    (mul_pos (mul_pos hv hfy) (show 0 < v + m*x by positivity))
  apply (mul_pos_iff_of_pos_right (show 0 < v + m*x by positivity)).mp
  unfold gap at *
  linear_combination h2 + h3 - (v + m*y) * he

theorem unique_gap_root (ha : 0 < a) (hv : 0 < v) (hm : 0 ≤ m) (hd : 0 < d)
    (h : ℝ) : ∃! u, max a (L v h) < u ∧ 0 < B a v u + a * h ∧ gap a v h d m u = 0 := by
  obtain ⟨x, hx, hright⟩ := gap_right ha hv hm hd h
  have hleft : gap a v h d m (max a (L v h)) < 0 := by
    unfold gap
    rcases le_total a (L v h) with h'|h'
    · rw [max_eq_right h', F_L hv]
      have := L_pos hv h
      simpa only [mul_zero, zero_mul, zero_sub, neg_lt_zero] using
        (show 0 < d * (v + m * L v h) by positivity)
    · rw [max_eq_left h', B_at_a]
      nlinarith [mul_nonneg hv.le (sq_nonneg (F v h a)),
        show 0 < d * (v + m*a) by positivity]
  have hh : Continuous (gap a v h d m) := by unfold gap F B; fun_prop
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hx.le hh.continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hleft.le, hright.le⟩)
  have hmu : max a (L v h) < u := lt_of_le_of_ne hu.1 (by intro eq; rw [eq, he] at hleft; exact lt_irrefl _ hleft)
  have hu0 := ha.trans (max_lt_iff.mp hmu).1
  have hf := (F_pos_iff hv hu0).mpr (max_lt_iff.mp hmu).2
  have hc : 0 < B a v u + a * h := by
    apply (mul_pos_iff_of_pos_left (mul_pos hv hf)).mp
    rw [sub_eq_zero.mp he]
    positivity
  refine ⟨u, ⟨hmu, hc, he⟩, ?_⟩
  rintro y ⟨hy, hcy, hey⟩
  rcases lt_trichotomy y u with h'|h'|h'
  · exact False.elim ((ne_of_gt (gap_past_root ha hv hm hy hcy hey h')) he)
  · exact h'
  exact False.elim ((ne_of_gt (gap_past_root ha hv hm hmu hc he h')) hey)

/-- Equation (107-4), with the strict inequalities selecting exactly the intended ray. -/
def IsRoot (a v h d u : ℝ) : Prop :=
  max a (L v h) < u ∧ 0 < B a v u + a * h ∧
    F v h u * (B a v u + a * h) = d * (1 + a * u / v)

theorem root_iff (hv : 0 < v) : IsRoot a v h d u ↔
      max a (L v h) < u ∧ 0 < B a v u + a * h ∧ gap a v h d a u = 0 := by
  unfold IsRoot gap
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  field_simp
  constructor <;> intro e <;> linarith

theorem jacobi_root_unique (ha : 0 < a) (hv : 0 < v) (hd : 0 < d) (h : ℝ) :
    ∃! u, IsRoot a v h d u := by
  simp_rw [root_iff hv]
  exact unique_gap_root ha hv ha.le hd h

def IsZeroRoot (a v R u : ℝ) : Prop :=
  max a (√v) < u ∧ 0 < B a v u ∧ (u ^ 2 - v) * B a v u = R

theorem L_zero (hv : 0 < v) : L v 0 = √v := by
  have := F_L hv 0
  unfold F at this
  apply (sq_eq_sq₀ (L_pos hv _).le (Real.sqrt_nonneg _)).mp
  linarith [Real.sq_sqrt hv.le]

theorem zero_root_unique (ha : 0 < a) (hv : 0 < v) (hR : 0 < R) :
    ∃! u, IsZeroRoot a v R u := by
  have eq : ∀ u, IsZeroRoot a v R u ↔
      max a (L v 0) < u ∧ 0 < B a v u + a * 0 ∧ gap a v 0 R 0 u = 0 := by
    intro u
    unfold IsZeroRoot gap F
    rw [L_zero hv]
    simp only [mul_zero, add_zero, zero_mul, sub_zero]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    rw [sub_eq_zero, mul_assoc, mul_comm R, mul_right_inj' hv.ne']
  simp_rw [eq]
  exact unique_gap_root ha hv le_rfl hR 0
end PermR107Core.Jacobi
