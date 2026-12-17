module
public import PermR107Core.JacobiQuadrature
public import PermR107Core.JacobiBranches

@[expose] public section
noncomputable section
namespace PermR107Core.Jacobi
variable {a v h κ R u b c x y : ℝ}

theorem upper_atom_weight (hv : 0 < v) (hd : 0 < delta v R h)
    (h1 : x+y = -2*b) (h2 : x*y = -c)
    (ht : 0 < v-c) (hs : (2*b+h)*v = (v-c)*u) (he : delta v R h = (v-c)*F v h u) :
    weight v u x y = 1 / (1 + u^2/v + (F v h u)^2/delta v R h) := by
  have eq : (u-x)*(u-y) = (v-c) * kernel v h (delta v R h) u u := by
    rw [← kernel_poly hv hd hs he]
    linear_combination -u * h1 + h2
  unfold weight
  rw [h2, ← sub_eq_add_neg, eq, kernel, ← sq, ← sq, ← one_mul (v-c)]
  field_simp

/-- Equation (107-5). The three nodes and their weights are constructed by
    interpolation at the roots of (X-u) P(X), with no assumed quadrature rule. -/
theorem exact_jacobi_extremality (ha : 0 < a) (hv : 0 < v) (hd : 0 < delta v R h)
    (hu : IsRoot a v h (delta v R h) u) (hb : 0 ≤ slope a v h u) (hh : h ≤ κ)
    (hcomp : slope a v h u = 0 ∨ h = min κ (√(R/v))) :
    Sharp a v κ R (opt a v h (delta v R h) u) h 3 := by
  let b := slope a v h u
  let c := a * (2*(u+b))-u^2
  have hau := (max_lt_iff.mp hu.1).1
  have hu0 := ha.trans hau
  have hf := (F_pos_iff hv hu0).mpr (max_lt_iff.mp hu.1).2
  have hc : c = a * (2*(u+b))-u^2 := rfl
  obtain ⟨ht, hs, he⟩ := root_parameters ha hv hd hu rfl hc
  obtain ⟨x,y,hxy,hya,h1,h2,hx,hy⟩ := low_roots ha hv hau hf hc hs
  have hyu := hya.trans hau
  let p := ![weight v x y u, weight v y x u, weight v u x y]
  let z := ![x,y,u]
  have H : ExactLaw v h R p z := quadrature_three hv hxy hyu h1 h2 hx hy ht hs he
  have hval : value a p z = opt a v h (delta v R h) u := by
    unfold value opt
    rw [Fin.sum_univ_three]
    change weight v x y u * max (x-a) 0 ^ 2 + weight v y x u * max (y-a) 0 ^ 2 +
      weight v u x y * max (u-a) 0 ^ 2 = _
    rw [max_eq_right (sub_nonpos.mpr (hxy.trans hya).le), max_eq_right (sub_nonpos.mpr hya.le),
      max_eq_left (sub_nonneg.mpr hau.le), upper_atom_weight hv hd h1 h2 ht hs he]
    ring
  have hd' : 0 < 2 * (u+b) := mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hu0 hb)
  have hsat : ∀ i, (z i ^ 2 + 2*b*z i - c)^2 = max (z i - a) 0 ^ 2 * (2*(u+b))^2 := by
    intro i
    fin_cases i
    · apply lower_contact (hxy.trans hya)
      linear_combination x * h1 - h2
    · apply lower_contact hya
      linear_combination y * h1 - h2
    exact upper_contact hau hc
  refine ⟨?_, hh, p, z, H, hval, Or.inr ⟨u,b,c,hb,hd',hc,hcomp,hsat⟩⟩
  intro ι inst q w H'
  rw [← hval]
  refine exact_tangent_optimum H H' hb hd' hc ?_ hsat
  rcases hcomp with h0 | heq
  · exact Or.inl h0
  right
  rcases min_choice κ (√(R/v)) with h'|h'
  · rw [heq,h']; exact H'.third
  rw [heq,h']; exact H'.upper_skew hv

theorem zero_slope_extremality (ha : 0 < a) (hv : 0 < v)
    (hy : IsZeroRoot a v R y) (hh : h ≤ κ)
    (hstar : star a v y < h) (hly : L v h < y) :
    Sharp a v κ R (opt a v (star a v y) (delta v R (star a v y)) y) (star a v y) 3 := by
  obtain ⟨hd,hu,hb⟩ := star_root ha hv hy hstar hly
  exact exact_jacobi_extremality ha hv hd hu hb.ge (hstar.le.trans hh) (Or.inl hb)

end PermR107Core.Jacobi
