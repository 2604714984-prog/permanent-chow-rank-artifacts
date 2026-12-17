module
public import PermR107Core.JacobiSpectral
public import PermR107Core.JacobiMeasure

@[expose] public section
noncomputable section
namespace PermR107Core.Jacobi
open MeasureTheory

variable {a v h κ R u : ℝ}

def objectives (a v κ R : ℝ) : Set ℝ := {z | ∃ μ, Moments v κ R μ ∧ z = pay a μ}

/-- Both the value and a first-coordinate spectral optimizer. -/
structure ThreeOpt (a v κ R h u : ℝ) : Prop where
  interior : 0 < delta v R h
  root : IsRoot a v h (delta v R h) u
  slope_nonneg : 0 ≤ slope a v h u
  sharp : Sharp a v κ R (opt a v h (delta v R h) u) h 3
  maximum : IsGreatest (objectives a v κ R) (opt a v h (delta v R h) u)
  spectral : ∃ p x : Fin 3 → ℝ, ExactLaw v h R p x ∧ SpectralLaw v h (delta v R h) u p x ∧
    Moments v κ R (atoms p x) ∧ pay a (atoms p x) = opt a v h (delta v R h) u

def TwoOpt (a v κ R h : ℝ) : Prop :=
  Sharp a v κ R (twoValue a v h) h 2 ∧
  IsGreatest (objectives a v κ R) (twoValue a v h)

def SlackOpt (a v κ R h : ℝ) : Prop :=
  ∃ y, IsZeroRoot a v R y ∧ 0 < star a v y ∧ star a v y < h ∧
    slope a v (star a v y) y = 0 ∧ ThreeOpt a v κ R (star a v y) y

theorem three_opt (ha : 0 < a) (hv : 0 < v) (hd : 0 < delta v R h)
    (hu : IsRoot a v h (delta v R h) u) (hb : 0 ≤ slope a v h u) (hh : h ≤ κ)
    (hcomp : slope a v h u = 0 ∨ h = min κ (√(R/v))) :
    ThreeOpt a v κ R h u := by
  have S := exact_jacobi_extremality ha hv hd hu hb hh hcomp
  obtain ⟨p,x,E,O,_,_,_,_,he⟩ := spectral_attainment ha hv hd hu
  have H := E.feasible hv hh
  refine ⟨hd,hu,hb,S,S.measure_maximum hv,p,x,E,O,H.measure,?_⟩
  rw [pay, integral_atoms H.pos]
  exact he

theorem slack_opt (ha : 0 < a) (hv : 0 < v) (hr : 0 < R) (hh : h ≤ κ)
    (hslack : ∀ y, IsZeroRoot a v R y → 0 < star a v y ∧ star a v y < h ∧ L v h < y) :
    SlackOpt a v κ R h := by
  obtain ⟨y, hy, _⟩ := zero_root_unique ha hv hr
  obtain ⟨h0, h1, h2⟩ := hslack y hy
  obtain ⟨hd,hu,hb⟩ := star_root ha hv hy h1 h2
  exact ⟨y,hy,h0,h1,hb,three_opt ha hv hd hu hb.ge (h1.le.trans hh) (Or.inl hb)⟩

theorem delta_nonneg (hv : 0 < v) (hr : 0 ≤ R) (hk : -√(R/v) ≤ κ)
    (hh : h = min κ (√(R/v))) : 0 ≤ delta v R h := by
  have ht : |h| ≤ √(R/v) := by
    rw [hh, abs_le]
    exact ⟨le_min hk (by linarith [Real.sqrt_nonneg (R/v)]),min_le_right _ _⟩
  rw [Real.le_sqrt (abs_nonneg _) (div_nonneg hr hv.le), sq_abs, le_div_iff₀ hv] at ht
  exact sub_nonneg.mpr ht

/-- Proposition 4, covering the full feasible parameter space and all Borel laws.
    The two scalar roots are unique by jacobi_root_unique and zero_root_unique. -/
theorem proposition_four (ha : 0 < a) (hv : 0 < v) (hr : 0 ≤ R) (hk : -√(R/v) ≤ κ) :
    let h := min κ (√(R/v))
    (0 < delta v R h ∧ ∃ u, IsRoot a v h (delta v R h) u ∧
      (ThreeOpt a v κ R h u ∨ (slope a v h u < 0 ∧ SlackOpt a v κ R h))) ∨
    (delta v R h = 0 ∧
      ((h ≤ 0 ∧ TwoOpt a v κ R h) ∨
       (0 < h ∧ a < L v h ∧ 0 ≤ L v h ^2 - 2*a*L v h + v^2/(L v h)^2 ∧ TwoOpt a v κ R h) ∨
       (0 < h ∧ ¬ (a < L v h ∧ 0 ≤ L v h ^2 - 2*a*L v h + v^2/(L v h)^2) ∧
         SlackOpt a v κ R h))) := by
  let h := min κ (√(R/v))
  have hh : h ≤ κ := min_le_left _ _
  rcases (delta_nonneg hv hr hk (h := h) rfl).eq_or_lt with hd | hd
  · refine Or.inr ⟨hd.symm,?_⟩
    rcases le_or_gt h 0 with h0|h0
    · have S := boundary_nonpositive (a := a) hv hd.symm h0 rfl
      exact Or.inl ⟨h0,S,S.measure_maximum hv⟩
    right
    by_cases hg : a < L v h ∧ 0 ≤ L v h ^2 - 2*a*L v h + v^2/(L v h)^2
    · have S := boundary_positive ha hv hd.symm (κ := κ) rfl hg.1 hg.2
      exact Or.inl ⟨h0,hg.1,hg.2,S,S.measure_maximum hv⟩
    have hR : 0 < R := by unfold delta at hd; linarith [mul_pos (sq_pos_of_pos h0) hv]
    exact Or.inr ⟨h0,hg,slack_opt ha hv hR hh
      (fun _ hy => boundary_zero_branch ha hv h0 hd.symm hy hg)⟩
  obtain ⟨u,hu,_⟩ := jacobi_root_unique ha hv hd h
  refine Or.inl ⟨hd,u,hu,?_⟩
  rcases le_or_gt 0 (slope a v h u) with hb|hb
  · exact Or.inl (three_opt ha hv hd hu hb hh (Or.inr rfl))
  have hR : 0 < R := by unfold delta at hd; linarith [mul_nonneg (sq_nonneg h) hv.le]
  exact Or.inr ⟨hb,slack_opt ha hv hR hh (fun _ hy => negative_slope_branch ha hv hu hb hy)⟩

/-- The first regression is an attained maximum, not just a numerical value
    at a single candidate law. -/
theorem jacobi_maximum_6_625 :
    IsGreatest (objectives (4/25) (1/25) (1/5) (2/625)) (6/625) := by
  have hh : (1/5:ℝ) = min (1/5) (√((2/625)/(1/25))) := by
    rw [min_eq_left]
    rw [Real.le_sqrt' (by norm_num)]
    norm_num
  have hu : IsRoot (4/25) (1/25) (1/5) (delta (1/25) (2/625) (1/5)) (2/5) := by
    rw [IsRoot, max_lt_iff, ← F_pos_iff (by norm_num) (by norm_num)]
    norm_num [F,B,delta]
  have S := three_opt (κ := 1/5) (by norm_num) (by norm_num)
    (by norm_num [delta]) hu (by norm_num [slope,B]) le_rfl (Or.inr hh)
  have he := S.maximum
  norm_num [opt,F,delta] at he
  exact he

theorem jacobi_maximum_73_64 :
    IsGreatest (objectives (73/64) 1 1 (21/16)) (385/4096) ∧
    ThreeOpt (73/64) 1 1 (21/16) (7/8) 2 ∧ slope (73/64) 1 (7/8) 2 = 0 := by
  have hu : IsRoot (73/64) 1 (7/8) (delta 1 (21/16) (7/8)) 2 := by
    rw [IsRoot, max_lt_iff, ← F_pos_iff (by norm_num) (by norm_num)]
    norm_num [F,B,delta]
  have hb : slope (73/64) 1 (7/8) 2 = 0 := by norm_num [slope,B]
  have S := three_opt (κ := 1) (by norm_num) (by norm_num) (by norm_num [delta]) hu
    hb.ge (by norm_num) (Or.inl hb)
  have he := S.maximum
  norm_num [opt,F,delta] at he
  exact ⟨he,S,hb⟩

end PermR107Core.Jacobi
