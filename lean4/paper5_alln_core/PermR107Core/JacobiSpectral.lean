module
public import PermR107Core.JacobiThree
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse


@[expose] public section
noncomputable section
namespace PermR107Core.Jacobi
open Matrix
variable {v h R u b c a : ℝ} {p x : Fin 3 → ℝ}

/-- The real Jacobi matrix of Proposition 4(a). -/
def jacobiMatrix (v h d u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, √v, 0; √v, h, √(d/v); 0, √(d/v), u - d*u/(v * F v h u)]

def basisRows (v h d : ℝ) (p x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![fun i => √(p i), fun i => √(p i)*x i/√v, fun i => √(p i)*F v h (x i)/√d]

theorem ExactLaw.cross (H : ExactLaw v h R p x) (hv : 0 < v) :
    (∑ i, p i * F v h (x i)) = 0 ∧ (∑ i, p i * x i * F v h (x i)) = 0 ∧
    (∑ i, p i * F v h (x i)^2) = delta v R h := by
  have hf := H.feasible hv le_rfl
  refine ⟨?_,?_,?_⟩
  · have he (i) : p i * F v h (x i) = p i * x i ^2 - h*(p i*x i) - v*p i := by unfold F; ring
    simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, H.second, H.mean, H.mass]
    ring
  · have he (i) : p i * x i * F v h (x i) = p i * x i ^3 - h*(p i*x i^2) - v*(p i*x i) := by
      unfold F; ring
    simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, H.third, H.second, H.mean]
    ring
  rw [hf.residual, H.fourth, H.third]
  unfold delta
  ring

theorem basisRows_orthogonal (H : ExactLaw v h R p x) (hv : 0 < v) (hd : 0 < delta v R h) :
    basisRows v h (delta v R h) p x * (basisRows v h (delta v R h) p x)ᵀ = 1 := by
  let d := delta v R h
  let O := basisRows v h d p x
  have hp (i) : √(p i)^2 = p i := Real.sq_sqrt (H.pos i).le
  obtain ⟨hf,hxf,hff⟩ := H.cross hv
  have e00 : ∑ i, O 0 i * O 0 i = 1 := by
    change ∑ i, √(p i) * √(p i) = 1
    simp_rw [← sq, hp, H.mass]
  have e01 : ∑ i, O 0 i * O 1 i = 0 := by
    have he (i) : O 0 i * O 1 i = p i*x i/√v := by
      change √(p i) * (√(p i) * x i / √v) = _
      rw [← mul_div_assoc, ← mul_assoc, ← sq, hp]
    simp_rw [he, ← Finset.sum_div, H.mean, zero_div]
  have e02 : ∑ i, O 0 i * O 2 i = 0 := by
    have he (i) : O 0 i * O 2 i = p i*F v h (x i)/√d := by
      change √(p i) * (√(p i) * F v h (x i) / √d) = _
      rw [← mul_div_assoc, ← mul_assoc, ← sq, hp]
    simp_rw [he, ← Finset.sum_div, hf, zero_div]
  have e11 : ∑ i, O 1 i * O 1 i = 1 := by
    have he (i) : O 1 i * O 1 i = p i*x i^2/v := by
      change (√(p i)*x i/√v) * (√(p i)*x i/√v) = _
      rw [← sq, div_pow, mul_pow, hp, Real.sq_sqrt hv.le]
    simp_rw [he, ← Finset.sum_div, H.second, div_self hv.ne']
  have e12 : ∑ i, O 1 i * O 2 i = 0 := by
    have he (i) : O 1 i * O 2 i = p i*x i*F v h (x i)/(√v*√d) := by
      change (√(p i)*x i/√v) * (√(p i)*F v h (x i)/√d) = _
      rw [div_mul_div_comm, mul_mul_mul_comm, ← sq, hp, mul_assoc]
    simp_rw [he, ← Finset.sum_div, hxf, zero_div]
  have e22 : ∑ i, O 2 i * O 2 i = 1 := by
    have he (i) : O 2 i * O 2 i = p i*F v h (x i)^2/d := by
      change (√(p i)*F v h (x i)/√d) * (√(p i)*F v h (x i)/√d) = _
      rw [← sq, div_pow, mul_pow, hp, Real.sq_sqrt hd.le]
    simp_rw [he, ← Finset.sum_div, hff]
    exact div_self hd.ne'
  have esymm (i j : Fin 3) : ∑ k, O i k * O j k = ∑ k, O j k * O i k :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  change O * Oᵀ = 1
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp <;> first | assumption | rwa [esymm]

theorem node_recurrence (hv : 0 < v) (hf : 0 < F v h u)
    (hs : (2*b+h)*v = (v-c)*u) (he : delta v R h = (v-c)*F v h u)
    {z : ℝ} (hz : (z-u)*(z^2 + 2*b*z - c) = 0) :
    v * (z - (u - delta v R h*u/(v*F v h u))) * F v h z = delta v R h*z := by
  have ht : delta v R h*u/(v*F v h u) = (v-c)*u/v := by
    rw [he]; field_simp
  rw [ht, show v * (z - (u - (v-c)*u/v)) = v*(z-u) + (v-c)*u by field_simp; ring]
  unfold F at *
  linear_combination v*hz - z*(z-u)*hs - z*he

theorem eigenbasis (hv : 0 < v) (hd : 0 < delta v R h) (hf : 0 < F v h u)
    (hs : (2*b+h)*v = (v-c)*u) (he : delta v R h = (v-c)*F v h u)
    (hn : ∀ i, (x i-u)*(x i^2 + 2*b*x i - c) = 0) (p : Fin 3 → ℝ) :
    jacobiMatrix v h (delta v R h) u * basisRows v h (delta v R h) p x =
      basisRows v h (delta v R h) p x * diagonal x := by
  let d := delta v R h
  have hvs := Real.sqrt_pos.mpr hv
  have hds : 0 < √d := Real.sqrt_pos.mpr hd
  have hsqrt : √(d/v) = √d / √v := Real.sqrt_div hd.le v
  have hv2 := Real.sq_sqrt hv.le
  have hd2 : √d ^ 2 = d := Real.sq_sqrt hd.le
  ext i j
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i
  · change 0*√(p j) + √v * (√(p j)*x j/√v) + 0 * _ = √(p j)*x j
    field_simp
    ring
  · change √v * √(p j) + h*(√(p j)*x j/√v) + √(d/v) * (√(p j)*F v h (x j)/√d) =
      (√(p j)*x j/√v)*x j
    rw [hsqrt]
    unfold F
    field_simp
    linear_combination √(p j) * hv2
  · let Z := u - d*u/(v*F v h u)
    change 0 * √(p j) + √(d/v)*(√(p j)*x j/√v) + Z * (√(p j)*F v h (x j)/√d) =
      (√(p j)*F v h (x j)/√d)*x j
    rw [hsqrt, zero_mul, zero_add, div_mul_div_comm, ← sq, hv2]
    have hz : v*(x j-Z)*F v h (x j) = d*x j := node_recurrence hv hf hs he (hn j)
    field_simp
    linear_combination -√(p j) * hz + √(p j) * x j * hd2

/-- A concrete orthogonal diagonalization and squared first-row weights, so
    the three atoms are exactly the first-coordinate spectral measure. -/
def SpectralLaw (v h d u : ℝ) (p x : Fin 3 → ℝ) : Prop :=
  ∃ O : Matrix (Fin 3) (Fin 3) ℝ, O * Oᵀ = 1 ∧ Oᵀ * O = 1 ∧
    jacobiMatrix v h d u = O * diagonal x * Oᵀ ∧ (∀ i, (O 0 i)^2 = p i)

theorem spectral_law (hv : 0 < v) (hd : 0 < delta v R h) (hf : 0 < F v h u)
    (hs : (2*b+h)*v = (v-c)*u) (he : delta v R h = (v-c)*F v h u)
    (hn : ∀ i, (x i-u)*(x i^2 + 2*b*x i - c) = 0) (H : ExactLaw v h R p x) :
    SpectralLaw v h (delta v R h) u p x := by
  let O := basisRows v h (delta v R h) p x
  have ho : O * Oᵀ = 1 := basisRows_orthogonal H hv hd
  have heig := eigenbasis hv hd hf hs he hn p
  refine ⟨O,ho,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp ho,?_,?_⟩
  · rw [← heig, Matrix.mul_assoc, ho, Matrix.mul_one]
  intro i
  exact Real.sq_sqrt (H.pos i).le

theorem spectral_attainment (ha : 0 < a) (hv : 0 < v) (hd : 0 < delta v R h)
    (hu : IsRoot a v h (delta v R h) u) :
    ∃ p x : Fin 3 → ℝ, ExactLaw v h R p x ∧ SpectralLaw v h (delta v R h) u p x ∧
      x 2 = u ∧ x 0 < x 1 ∧ x 1 < a ∧
      p 2 = 1 / (1 + u^2/v + (F v h u)^2/delta v R h) ∧
      value a p x = opt a v h (delta v R h) u := by
  let b := slope a v h u
  let c := a * (2*(u+b))-u^2
  have hau := (max_lt_iff.mp hu.1).1
  have hu0 := ha.trans hau
  have hf := (F_pos_iff hv hu0).mpr (max_lt_iff.mp hu.1).2
  have hc : c = a * (2*(u+b))-u^2 := rfl
  obtain ⟨ht, hs, he⟩ := root_parameters ha hv hd hu rfl hc
  obtain ⟨r,s,hrs,hsa,h1,h2,hr,hs'⟩ := low_roots ha hv hau hf hc hs
  have hsu := hsa.trans hau
  let p := ![weight v r s u, weight v s r u, weight v u r s]
  let z := ![r,s,u]
  have H : ExactLaw v h R p z := quadrature_three hv hrs hsu h1 h2 hr hs' ht hs he
  have nodes : ∀ i, (z i-u)*(z i^2 + 2*b*z i - c) = 0 := by
    intro i
    fin_cases i
    · apply mul_eq_zero_of_right
      change r^2+2*b*r-c = 0
      linear_combination r * h1 - h2
    · apply mul_eq_zero_of_right
      change s^2+2*b*s-c = 0
      linear_combination s * h1 - h2
    change (u-u)*(u^2+2*b*u-c) = 0
    ring
  have hw := upper_atom_weight hv hd h1 h2 ht hs he
  refine ⟨p,z,H,spectral_law hv hd hf hs he nodes H,rfl,hrs,hsa,hw,?_⟩
  unfold value opt
  rw [Fin.sum_univ_three]
  change weight v r s u * max (r-a) 0 ^ 2 + weight v s r u * max (s-a) 0 ^ 2 +
    weight v u r s * max (u-a) 0 ^ 2 = _
  rw [max_eq_right (sub_nonpos.mpr (hrs.trans hsa).le), max_eq_right (sub_nonpos.mpr hsa.le),
    max_eq_left (sub_nonneg.mpr hau.le), hw]
  ring

end PermR107Core.Jacobi
