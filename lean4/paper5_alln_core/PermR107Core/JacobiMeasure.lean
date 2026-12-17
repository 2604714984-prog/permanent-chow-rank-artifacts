module
public import PermR107Core.JacobiTwo
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section
noncomputable section
namespace PermR107Core.Jacobi
open MeasureTheory

/-- Moment constraints for an arbitrary Borel probability law on the real line.
    Integrability records that the four displayed moments are finite. -/
structure Moments (v κ R : ℝ) (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  i1 : Integrable (fun x => x) μ
  i2 : Integrable (fun x => x ^ 2) μ
  i3 : Integrable (fun x => x ^ 3) μ
  i4 : Integrable (fun x => x ^ 4) μ
  mean : ∫ x, x ∂μ = 0
  second : ∫ x, x ^ 2 ∂μ = v
  third : ∫ x, x ^ 3 ∂μ ≤ κ * v
  fourth : (∫ x, x ^ 4 ∂μ) - v^2 ≤ R

variable {ι : Type*} [Fintype ι] {a v h κ R T u b c : ℝ} {μ : Measure ℝ}
  {p x : ι → ℝ} {n : ℕ}

def atoms (p x : ι → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac (x i)

theorem integrable_atoms (p x : ι → ℝ) (f : ℝ → ℝ) : Integrable f (atoms p x) := by
  apply integrable_finsetSum_measure.mpr
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem integral_atoms (hp : ∀ i, 0 ≤ p i) (x : ι → ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂atoms p x = ∑ i, p i * f (x i) := by
  unfold atoms
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp (integrable_atoms p x f))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp i), smul_eq_mul]

theorem Feasible.measure (H : Feasible v κ R p x) : Moments v κ R (atoms p x) := by
  refine ⟨⟨?_⟩, integrable_atoms _ _ _, integrable_atoms _ _ _, integrable_atoms _ _ _,
    integrable_atoms _ _ _, ?_, ?_, ?_, ?_⟩
  · unfold atoms
    rw [sum_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => H.pos i), H.mass, ENNReal.ofReal_one]
  · rw [integral_atoms H.pos]; exact H.mean
  · rw [integral_atoms H.pos]; exact H.second
  · rw [integral_atoms H.pos]; exact H.third
  rw [integral_atoms H.pos]; exact H.fourth

theorem Moments.quadratic (H : Moments v κ R μ) (b c : ℝ) :
    Integrable (fun x => (x^2 + 2*b*x - c)^2) μ ∧
    (∫ x, (x^2 + 2*b*x - c)^2 ∂μ) = (∫ x, x^4 ∂μ) + 4*b*(∫ x, x^3 ∂μ) +
      (4*b^2 - 2*c)*v + c^2 := by
  let := H.prob
  have eq : (fun x : ℝ => (x^2 + 2*b*x - c)^2) =
      (fun x => x^4 + 4*b*x^3 + (4*b^2 - 2*c)*x^2 + c^2 - 4*b*c*x) := by
    funext x
    ring
  have hi3 := H.i3.const_mul (4*b)
  have hi2 := H.i2.const_mul (4*b^2-2*c)
  have hi0 := integrable_const (μ := μ) (c^2)
  have hi1 := H.i1.const_mul (4*b*c)
  rw [eq]
  refine ⟨(((H.i4.add hi3).add hi2).add hi0).sub hi1, ?_⟩
  have i43 : Integrable (fun x => x^4 + 4*b*x^3) μ := H.i4.add hi3
  have i432 : Integrable (fun x => x^4 + 4*b*x^3 + (4*b^2 - 2*c)*x^2) μ := i43.add hi2
  have i4320 : Integrable (fun x => x^4 + 4*b*x^3 + (4*b^2 - 2*c)*x^2 + c^2) μ := i432.add hi0
  rw [integral_sub i4320 hi1,
    integral_add i432 hi0, integral_add i43 hi2,
    integral_add H.i4 hi3, integral_const_mul, integral_const_mul, integral_const_mul,
    H.second, H.mean]
  simp

theorem Moments.residual (H : Moments v κ R μ) (h : ℝ) :
    Integrable (fun x => F v h x ^ 2) μ ∧
    (∫ x, F v h x ^ 2 ∂μ) = (∫ x, x^4 ∂μ) - v^2 + h^2*v - 2*h*(∫ x, x^3 ∂μ) := by
  have he : (fun x => F v h x ^ 2) =
      (fun x => (x ^ 2 + 2 * (-h / 2) * x - v)^2) := by funext x; unfold F; ring
  rw [he]
  refine ⟨(H.quadratic _ _).1, ?_⟩
  rw [(H.quadratic _ _).2]
  ring

theorem Moments.skew (H : Moments v κ R μ) (hv : 0 < v) :
    -√(R/v) ≤ κ ∧ (∫ x, x^3 ∂μ) ≤ √(R/v) * v := by
  let t := (∫ x, x^3 ∂μ) / v
  have ht : t*v = ∫ x, x^3 ∂μ := div_mul_cancel₀ _ hv.ne'
  have hq : 0 ≤ ∫ x, F v t x ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [(H.residual _).2, ← ht] at hq
  have hta : |t| ≤ √(R/v) := by
    apply Real.le_sqrt (abs_nonneg _) _ |>.mpr
    · rw [sq_abs, le_div_iff₀ hv]
      nlinarith [H.fourth]
    rw [le_div_iff₀ hv]
    nlinarith [H.fourth, mul_nonneg (sq_nonneg t) hv.le]
  obtain ⟨hl, hu⟩ := abs_le.mp hta
  refine ⟨hl.trans ((div_le_iff₀ hv).mpr H.third), ?_⟩
  rw [← ht]
  exact mul_le_mul_of_nonneg_right hu hv.le

theorem measure_feasible_iff (hv : 0 < v) (hr : 0 ≤ R) :
    (∃ μ : Measure ℝ, Moments v κ R μ) ↔ -√(R/v) ≤ κ := by
  constructor
  · rintro ⟨μ,H⟩; exact (H.skew hv).1
  intro hk
  obtain ⟨_,_,_,H⟩ := (feasible_iff hv hr).mpr hk
  exact ⟨_,H.measure⟩

theorem Moments.boundary_support (H : Moments v κ R μ)
    (hd : delta v R h = 0) (hh : h ≤ 0) (hk : h = min κ (√(R/v))) :
    ∀ᵐ x ∂μ, F v h x = 0 := by
  have h3 : h^2*v ≤ h * (∫ x, x ^ 3 ∂μ) := by
    rcases min_choice κ (√(R/v)) with h'|h'
    · rw [hk, h', pow_two, mul_assoc]
      exact mul_le_mul_of_nonpos_left H.third (by linarith)
    have h0 : h = 0 := by linarith [Real.sqrt_nonneg (R/v)]
    simp [h0]
  have hle : ∫ x, F v h x ^ 2 ∂μ = 0 := by
    apply le_antisymm _ (integral_nonneg (fun _ => sq_nonneg _))
    rw [(H.residual h).2]
    unfold delta at hd
    linarith only [h3, hd, H.fourth]
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (H.residual h).1).mp hle
  exact he.mono fun _ hx => sq_eq_zero_iff.mp hx

/-- The rigid boundary also fixes integrals of every test function on the line. -/
theorem Moments.boundary_unique (hv : 0 < v) (H : Moments v κ R μ)
    (hd : delta v R h = 0) (hh : h ≤ 0) (hk : h = min κ (√(R/v))) (f : ℝ → ℝ) :
    (∫ x, f x ∂μ) =
      ∑ i, twoP (L v h) (h-L v h) i * f (twoX (L v h) (h-L v h) i) := by
  let := H.prob
  let l := L v h
  let m := h-l
  have hml : m < l := by unfold m l; linarith [L_pos hv h]
  have hden := sub_pos.mpr hml
  let c0 := (l*f m - m*f l)/(l-m)
  let c1 := (f l-f m)/(l-m)
  have he : f =ᵐ[μ] (fun x => c0 + c1*x) := by
    apply (H.boundary_support hd hh hk).mono
    intro x hx
    rw [F_factor hv] at hx
    have he' : x = l ∨ x = m := by
      unfold m l
      rcases mul_eq_zero.mp hx with ht|ht
      · exact Or.inl (sub_eq_zero.mp ht)
      exact Or.inr (by linarith)
    unfold c0 c1
    rcases he' with rfl|rfl <;> field_simp <;> ring
  rw [integral_congr_ae he, integral_add (integrable_const c0) (H.i1.const_mul c1),
    integral_const_mul, H.mean, Fin.sum_univ_two]
  change (∫ _ : ℝ, c0 ∂μ) + c1*0 = l/(l-m)*f m + -m/(l-m)*f l
  simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]
  unfold c0
  field_simp
  ring

theorem Moments.tangent_upper (hv : 0 < v) (H : Moments v κ R μ)
    (E : ExactLaw v h R p x) (hb : 0 ≤ b) (hd : 0 < 2*(u+b))
    (hc : c = a*(2*(u+b))-u^2) (hcomp : b = 0 ∨ h = min κ (√(R/v)))
    (hsat : ∀ i, (x i ^ 2 + 2*b*x i - c)^2 = max (x i - a) 0 ^ 2 * (2*(u+b))^2) :
    (∫ x, max (x-a) 0 ^ 2 ∂μ) ≤ value a p x := by
  have h3 : 4*b * (∫ x, x ^ 3 ∂μ) ≤ 4*b * (h*v) := by
    rcases hcomp with rfl|hk
    · simp
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases min_choice κ (√(R/v)) with h'|h'
    · rw [hk,h']; exact H.third
    rw [hk,h']; exact (H.skew hv).2
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    ((H.quadratic b c).1.div_const ((2*(u+b))^2))
    (Filter.Eventually.of_forall (fun _ => tangent_majorant hd hc))).trans
  rw [integral_div, div_le_iff₀ (sq_pos_of_pos hd), (H.quadratic _ _).2, value, Finset.sum_mul]
  simp_rw [mul_assoc (p _) _ ((2*(u+b))^2), ← hsat]
  rw [quadratic_moments p x E.mass E.mean E.second, E.third]
  linarith only [h3, H.fourth, E.fourth]

def pay (a : ℝ) (μ : Measure ℝ) : ℝ := ∫ x, max (x-a) 0 ^ 2 ∂μ

/-- A finite exact certificate proves an attained maximum over *all* Borel laws. -/
theorem Sharp.measure_maximum (S : Sharp a v κ R T h n) (hv : 0 < v) :
    IsGreatest {z : ℝ | ∃ μ, Moments v κ R μ ∧ z = pay a μ} T := by
  obtain ⟨p,x,E,e,cert⟩ := S.attained
  constructor
  · have H := E.feasible hv S.admissible
    refine ⟨atoms p x,H.measure,?_⟩
    rw [pay,integral_atoms H.pos]
    exact e.symm
  rintro _ ⟨μ,H,rfl⟩
  rcases cert with ⟨hd,hh,hk⟩ | ⟨u,b,c,hb,hd,hc,hcomp,hsat⟩
  · rw [pay, H.boundary_unique hv hd hh hk]
    exact S.upper _ _ ((boundary_atoms hv hd).feasible hv S.admissible)
  rw [← e]
  exact H.tangent_upper hv E hb hd hc hcomp hsat

end PermR107Core.Jacobi
