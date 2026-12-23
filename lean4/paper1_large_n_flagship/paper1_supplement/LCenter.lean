import PermExit1P1.EvenGain

/-! Lemma 21. Center the occupation variables on either layer while
keeping both normalizing constants fixed at their original values. -/
noncomputable section
namespace Paper1.Center
open Perm86.P1 Real
variable {N D j q u v : ℕ} {c : ℝ}

theorem even_at_layer (S : SpectralData N D j c) (lo : N ≤ 3*j)
    (hi : 3*(j+D) ≤ 2*N) (hq : q = j ∨ q = j+D) (hs : u+v ≤ D) (hv : Even v) :
    ‖uFactor D ((q:ℂ)/N) S.minus u v - S.tCoef q u v‖*(N:ℝ)^D ≤
      gainCost D c * delta N q := by
  have hc := S.positive
  have hn : 0 < N := S.degree.1.trans S.degree.2
  have ht := S.positiveConstants.1
  have hz := zeroCostNonneg D D
  have ha := basePos D hc
  have hd := deltaPos q hn
  let x := (q:ℂ)/N
  let y := ((N-q:ℕ):ℂ)/N
  let a := S.factorAt (N-q) (N-j) (u+v)
  let b := S.factorAt q (j+D) (u+v)
  have hx := centerNorm (q := q) hn (by omega) (by omega)
  have hy := centerNorm (q := N-q) hn (by omega) (by omega)
  have he : ‖(a*y^(u+v)-b*x^(u+v))*(S.total:ℂ)‖ ≤ 2*zeroCost D D/N := by
    rw [sub_mul,two_mul,add_div]
    refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans (add_le_add
      (S.factorApprox hs (by omega) (by omega) (by omega) (by omega)) ?_)
    rw [norm_sub_rev]
    exact S.factorApprox hs (by omega) (by omega) (by omega) (by omega)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at he
  have h1 : ‖a*y^(u+v)-b*x^(u+v)‖*(N:ℝ)^D ≤ 2*zeroCost D D/c * delta N q := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_assoc,mul_comm ((N:ℝ)^D)]
    refine (mul_le_mul_of_nonneg_left S.density (norm_nonneg _)).trans (he.trans ?_)
    rw [delta,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (by simp)) (by positivity)
  have h2 : ‖x^(u+v)-y^(u+v)‖ ≤ D*2*delta N q := by
    rw [mul_assoc]
    exact (centerPower x y hx.2 hy.2 _).trans
      (mul_le_mul (by exact_mod_cast hs) (centerGap hn (by omega)) (norm_nonneg _) (by positivity))
  have h3 : ‖b‖*(N:ℝ)^D ≤ baseCost D c := S.tNorm lo hi hq hs
  have hr : 1-(q:ℂ)/N = ((N-q:ℕ):ℂ)/N := by
    rw [Nat.cast_sub (by omega : q ≤ N)]
    have hp : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [uFactor,hr,hv.neg_one_pow,one_mul]
  change ‖a-b‖*(N:ℝ)^D ≤ _
  refine (mul_le_mul_of_nonneg_right (clearCenter hy.1 hs) (by positivity : 0 ≤ (N:ℝ)^D)).trans ?_
  change 3^D * ‖(a-b)*y^(u+v)‖ * (N:ℝ)^D ≤ _
  rw [mul_assoc,show (a-b)*y^(u+v) = a*y^(u+v)-b*x^(u+v) + b*(x^(u+v)-y^(u+v)) by ring,
    gainCost,add_mul]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [mul_assoc,add_mul,mul_assoc (baseCost D c)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (norm_add_le ..) (by positivity : 0 ≤ (N:ℝ)^D)).trans ?_
  rw [add_mul,norm_mul,mul_right_comm ‖b‖]
  exact add_le_add h1 (mul_le_mul h3 h2 (norm_nonneg _) ha.le)

theorem even_both (S : SpectralData N D j c) (lo : N ≤ 3*j)
    (hi : 3*(j+D) ≤ 2*N) (hq : q = j ∨ q = j+D) (hs : u+v ≤ D) (hv : Even v) :
    ‖uFactor D ((q:ℂ)/N) S.minus u v - S.tCoef q u v‖*(N:ℝ)^D ≤
      gainCost D c * (D+1) * delta N j := by
  refine (even_at_layer S lo hi hq hs hv).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (gainPos D S.positive).le
  have h : |(q:ℝ)-N/2| ≤ |(j:ℝ)-N/2|+D := by
    rcases hq with rfl|rfl
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · rw [Nat.cast_add,show (j:ℝ)+D-N/2 = j-N/2+D by ring]
      simpa only [abs_of_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ D)] using
        abs_add_le ((j:ℝ)-N/2) (D:ℝ)
  rw [delta,delta,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [h, mul_nonneg (Nat.cast_nonneg D) (abs_nonneg ((j:ℝ)-N/2))]

end Paper1.Center
