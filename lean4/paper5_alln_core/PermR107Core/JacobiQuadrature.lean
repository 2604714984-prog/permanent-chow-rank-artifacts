module
public import PermR107Core.JacobiLaws

@[expose] public section
noncomputable section
namespace PermR107Core.Jacobi

variable {a v h κ R u b c x y : ℝ}

/-- Two low roots straddle the zero of 1 + xu/v, ensuring positive weights. -/
theorem low_roots (ha : 0 < a) (hv : 0 < v) (hau : a < u)
    (hf : 0 < F v h u) (hc : c = a * (2*(u+b)) - u^2)
    (hs : (2*b+h)*v = (v-c)*u) :
    ∃ x y : ℝ, x < y ∧ y < a ∧ x+y = -2*b ∧ x*y = -c ∧
      v+x*u < 0 ∧ 0 < v+y*u := by
  have hu := ha.trans hau
  have ht : (v - b*u)^2 < (b^2 + c)*u^2 := by
    have h := mul_pos hv hf
    unfold F at h
    nlinarith [congrArg (fun z => z*u) hs]
  have hr : 0 < b^2 + c := (mul_pos_iff_of_pos_right (sq_pos_of_pos hu)).mp
    ((sq_nonneg _).trans_lt ht)
  have hr' := Real.sq_sqrt hr.le
  have hr0 := Real.sqrt_pos.mpr hr
  have hab : 0 < a + b := by
    have hcomp : 0 < v + a*u := by positivity
    apply (mul_pos_iff_of_pos_right hcomp).mp
    have h := mul_pos hv hf
    unfold F at h
    nlinarith [congrArg (fun z => u*z) hc, mul_pos hu (sq_pos_of_pos (sub_pos.mpr hau))]
  have hsqa : √(b^2+c) < a+b := by
    rw [Real.sqrt_lt' hab]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hau)]
  have habs : |v-b*u| < √(b^2+c)*u := by
    apply (sq_lt_sq₀ (abs_nonneg _) (mul_pos hr0 hu).le).mp
    rw [sq_abs, mul_pow, hr']
    exact ht
  obtain ⟨hl,hright⟩ := abs_lt.mp habs
  exact ⟨-b-√(b^2+c),-b+√(b^2+c),by linarith,by linarith,by ring,by nlinarith,
    by linarith, by linarith⟩

def weight (v x y u : ℝ) := (v + y*u) / ((x-y)*(x-u))

theorem weights_three (hxy : x < y) (hyu : y < u) (v : ℝ) :
    weight v x y u + weight v y x u + weight v u x y = 1 ∧
    weight v x y u * x + weight v y x u * y + weight v u x y * u = 0 ∧
    weight v x y u * x^2 + weight v y x u * y^2 + weight v u x y * u^2 = v := by
  have hxu := hxy.trans hyu
  have h1 := sub_ne_zero.mpr hxy.ne
  have h2 := sub_ne_zero.mpr hyu.ne
  have h3 := sub_ne_zero.mpr hxu.ne
  unfold weight
  rw [show y-x = -(x-y) by ring, show u-x = -(x-u) by ring, show u-y = -(y-u) by ring]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

theorem quadrature_three (_hv : 0 < v) (hxy : x < y) (hyu : y < u)
    (h1 : x+y = -2*b) (h2 : x*y = -c)
    (hx : v+x*u < 0) (hy : 0 < v+y*u) (ht : 0 < v-c)
    (hs : (2*b+h)*v = (v-c)*u) (hd : delta v R h = (v-c)*F v h u) :
    ExactLaw v h R ![weight v x y u, weight v y x u, weight v u x y] ![x,y,u] := by
  obtain ⟨m0,m1,m2⟩ := weights_three hxy hyu v
  have hxu := hxy.trans hyu
  have m3 : weight v x y u * x^3 + weight v y x u * y^3 + weight v u x y * u^3 = h*v := by
    have eq : (x+y+u)*v + x*y*u = h*v := by rw [h1,h2]; linarith only [hs]
    rw [← eq]
    linear_combination x*y*u * m0 - (x*y + x*u + y*u) * m1 + (x+y+u) * m2
  have m4 : weight v x y u * x^4 + weight v y x u * y^4 + weight v u x y * u^4 - v^2 = R := by
    have eq : (x+y+u)*(h*v) - (x*y+(x+y)*u)*v - v^2 = R := by
      rw [h1,h2]
      unfold delta F at hd
      linear_combination (u-h) * hs - hd
    rw [← eq]
    linear_combination x*y*u * m1 - (x*y + x*u + y*u) * m2 + (x+y+u) * m3
  constructor
  · intro i
    fin_cases i
    · exact div_pos hy (mul_pos_of_neg_of_neg (sub_neg.mpr hxy) (sub_neg.mpr hxu))
    · exact div_pos_of_neg_of_neg hx (mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (sub_neg.mpr hyu))
    · exact div_pos (show 0 < v+x*y by rw [h2]; linarith)
        (mul_pos (sub_pos.mpr hxu) (sub_pos.mpr hyu))
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy.ne, hxy.ne', hxu.ne, hxu.ne', hyu.ne, hyu.ne']
  · rw [Fin.sum_univ_three]; exact m0
  · rw [Fin.sum_univ_three]; exact m1
  · rw [Fin.sum_univ_three]; exact m2
  · rw [Fin.sum_univ_three]; exact m3
  · rw [Fin.sum_univ_three]; exact m4

def kernel (v h d x u : ℝ) := 1 + x*u/v + F v h x * F v h u / d
def opt (a v h d u : ℝ) := (u-a)^2 / (1 + u^2/v + (F v h u)^2/d)

theorem root_parameters (ha : 0 < a) (hv : 0 < v) (hd : 0 < delta v R h)
    (hu : IsRoot a v h (delta v R h) u) (hb : b = slope a v h u)
    (hc : c = a*(2*(u+b))-u^2) :
    0 < v-c ∧ (2*b+h)*v = (v-c)*u ∧ delta v R h = (v-c)*F v h u := by
  have hau := (max_lt_iff.mp hu.1).1
  have hu0 := ha.trans hau
  have hf := (F_pos_iff hv hu0).mpr (max_lt_iff.mp hu.1).2
  have hs : (2*b+h)*v = (v-c)*u := by
    unfold slope at hb
    rw [eq_div_iff (by positivity)] at hb
    unfold B at hb
    rw [hc]
    linarith
  have ht : (v-c)*(v+a*u) = v*(B a v u + a*h) := by
    unfold B
    linear_combination -a * hs - v * hc
  have he : delta v R h = (v-c)*F v h u := by
    have hg := ((root_iff hv).mp hu).2.2
    unfold gap at hg
    apply mul_right_cancel₀ (show v+a*u ≠ 0 by positivity)
    linear_combination -hg - F v h u * ht
  exact ⟨(mul_pos_iff_of_pos_right hf).mp (he ▸ hd), hs, he⟩

theorem kernel_poly (hv : 0 < v) (hd : 0 < delta v R h)
    (hs : (2*b+h)*v = (v-c)*u) (he : delta v R h = (v-c)*F v h u) (x : ℝ) :
    x^2 + 2*b*x - c = (v-c) * kernel v h (delta v R h) x u := by
  unfold kernel
  have hf : (v-c) * (F v h x * F v h u / delta v R h) = F v h x := by
    rw [← mul_div_assoc, div_eq_iff hd.ne', he]
    ring
  rw [mul_add, hf, mul_add, ← mul_div_assoc]
  unfold F
  field_simp
  linear_combination x * hs

end PermR107Core.Jacobi
