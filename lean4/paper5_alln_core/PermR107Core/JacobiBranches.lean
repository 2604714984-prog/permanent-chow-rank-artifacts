module
public import PermR107Core.JacobiRoots

@[expose] public section
noncomputable section
namespace PermR107Core.Jacobi

variable {a v h u x y R : ℝ}

def star (a v x : ℝ) := x * B a v x / v

theorem gap_identity (a v h R x : ℝ) :
    gap a v h (delta v R h) a x =
    (v + a*x) * ((x^2-v)*B a v x - R) +
      (h*v - x*B a v x) * (h*v + a*(x^2-v)) := by
  unfold gap delta F
  ring

theorem lt_zero_root (ha : 0 < a) (hy : IsZeroRoot a v R y)
    (hax : a < x) (hx : v < x^2) (he : (x^2-v)*B a v x < R) : x < y := by
  by_contra! h
  have hya := (max_lt_iff.mp hy.1).1
  have hb : B a v y ≤ B a v x := by unfold B; nlinarith
  have hcmp := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hx.le)
  have hcmp' := mul_le_mul_of_nonneg_right (show y^2 - v ≤ x^2-v by nlinarith) hy.2.1.le
  linarith [hy.2.2]

theorem negative_slope_branch (ha : 0 < a) (hv : 0 < v)
    (hu : IsRoot a v h (delta v R h) u) (hb : slope a v h u < 0)
    (hy : IsZeroRoot a v R y) : 0 < star a v y ∧ star a v y < h ∧ L v h < y := by
  obtain ⟨hu1, hc, hg⟩ := (root_iff hv).mp hu
  obtain ⟨hau, hlu⟩ := max_lt_iff.mp hu1
  have hu0 := ha.trans hau
  unfold slope at hb
  have hneg := (div_lt_iff₀ (show 0 < 2*(v+a*u) by positivity)).mp hb
  have hh : 0 < h := by
    apply (mul_pos_iff_of_pos_right (show 0 < v + a*u by positivity)).mp
    linarith [mul_pos hu0 hc]
  have hsu : v < u^2 := by
    have := (F_pos_iff hv hu0).mpr hlu
    unfold F at this
    nlinarith
  have hsmall : (u^2-v)*B a v u < R := by
    rw [gap_identity] at hg
    apply sub_neg.mp
    apply (mul_lt_mul_iff_right₀ (show 0 < v+a*u by positivity)).mp
    have hp := mul_pos (show 0 < h*v - u*B a v u by linarith)
      (add_pos (mul_pos hh hv) (mul_pos ha (sub_pos.mpr hsu)))
    linarith
  have huy := lt_zero_root ha hy hau hsu hsmall
  have hgy := gap_past_root ha hv ha.le hu1 hc hg huy
  rw [gap_identity, hy.2.2, sub_self, mul_zero, zero_add] at hgy
  have hsy : v < y^2 := hsu.trans ((sq_lt_sq₀ hu0.le (hu0.trans huy).le).mpr huy)
  have hstar := (mul_pos_iff_of_pos_right
      (add_pos (mul_pos hh hv) (mul_pos ha (sub_pos.mpr hsy)))).mp hgy
  exact ⟨div_pos (mul_pos (hu0.trans huy) hy.2.1) hv,
      (div_lt_iff₀ hv).mpr (sub_pos.mp hstar), hlu.trans huy⟩

theorem boundary_zero_branch (ha : 0 < a) (hv : 0 < v) (hh : 0 < h)
    (hΔ : delta v R h = 0) (hy : IsZeroRoot a v R y)
    (hbad : ¬ (a < L v h ∧ 0 ≤ (L v h)^2 - 2*a*L v h + v^2/(L v h)^2)) :
    0 < star a v y ∧ star a v y < h ∧ L v h < y := by
  let l := L v h
  have hl : 0 < l := L_pos hv h
  have he : l^2 - h*l - v = 0 := F_L hv h
  have hsl : v < l^2 := by nlinarith
  have hly : l < y := by
    by_cases hal : a < l
    · have hlt := lt_of_not_ge (fun hc => hbad ⟨hal, hc⟩)
      change l^2 - 2*a*l + v^2/l^2 < 0 at hlt
      have hlt' := (div_lt_iff₀ (sq_pos_of_pos hl)).mp (show v^2/l^2 < -(l^2 - 2*a*l) by linarith)
      have hbl : B a v l * l < v*h := by
        apply (mul_lt_mul_iff_right₀ hl).mp
        unfold B
        nlinarith [congrArg (fun z => v*z) he]
      apply lt_zero_root ha hy hal hsl
      unfold delta at hΔ
      rw [show l^2-v = h*l by linarith]
      nlinarith [mul_lt_mul_of_pos_left hbl hh]
    · exact lt_of_le_of_lt (le_of_not_gt hal) (max_lt_iff.mp hy.1).1
  have hy0 := hl.trans hly
  have hfy := (F_pos_iff hv hy0).mpr hly
  have he' : (y^2-v)*B a v y = h^2*v := by unfold delta at hΔ; linarith [hy.2.2]
  unfold F at hfy
  have hstar := mul_lt_mul_of_pos_right (show h*y < y^2-v by linarith) hy.2.1
  refine ⟨div_pos (mul_pos hy0 hy.2.1) hv, (div_lt_iff₀ hv).mpr ?_, hly⟩
  apply (mul_lt_mul_iff_right₀ hh).mp
  linarith only [hstar, he']

theorem star_root (ha : 0 < a) (hv : 0 < v) (hy : IsZeroRoot a v R y)
    (hstar : star a v y < h) (hly : L v h < y) :
    0 < delta v R (star a v y) ∧ IsRoot a v (star a v y) (delta v R (star a v y)) y ∧
      slope a v (star a v y) y = 0 := by
  have hay := (max_lt_iff.mp hy.1).1
  have hy0 := ha.trans hay
  have hpos := div_pos (mul_pos hy0 hy.2.1) hv
  have hs : star a v y * v = y * B a v y := div_mul_cancel₀ _ hv.ne'
  have hfy : 0 < F v (star a v y) y := by
    have := (F_pos_iff hv hy0).mpr hly
    unfold F at *
    nlinarith
  have hd : delta v R (star a v y) = F v (star a v y) y * B a v y := by
    unfold delta F
    linear_combination -hy.2.2 - star a v y * hs
  refine ⟨hd.symm ▸ mul_pos hfy hy.2.1, (root_iff hv).mpr
    ⟨max_lt_iff.mpr ⟨hay, (F_pos_iff hv hy0).mp hfy⟩, add_pos hy.2.1 (mul_pos ha hpos), ?_⟩, ?_⟩
  · rw [gap_identity, hy.2.2, hs]
    ring
  · unfold slope
    rw [hs, sub_self, zero_div]

end PermR107Core.Jacobi
