module
public import PermPaper4Barriers.YoungPhysical
public import PermPaper4Barriers.BandLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Topology Real
noncomputable section
namespace PermPaper4Barriers.Young
@[expose] public section

theorem log_control {h : ℕ → ℕ} {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (hh : ∀ᶠ n : ℕ in atTop, (h n : ℝ) ≤ (1/2-ε)*n*log n) :
    ∀ᶠ n : ℕ in atTop, (1-ε)*(n:ℝ)^2 ≤ floorContent (slots n) (h n) ∧
      (h n : ℝ) ≤ floorContent (slots n) (h n) := by
  have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.bound he)
  filter_upwards [hh,hl,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2/ε))] with n hn hb h1 hn'
  change ‖log (n:ℝ)‖ ≤ ε * ‖(n:ℝ)‖ at hb
  have ha : 1 ≤ (n:ℝ) := by exact_mod_cast h1
  have hlog := Real.log_nonneg ha
  rw [Real.norm_of_nonneg hlog,Real.norm_of_nonneg (by positivity)] at hb
  have hsmall : (h n : ℝ) ≤ 1/2*ε*(n:ℝ)^2 := by
    apply hn.trans
    have ht : 0 ≤ (1/2-ε)*(n:ℝ) := mul_nonneg (by linarith) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hb ht,sq_nonneg (ε*(n:ℝ))]
  have hbig : 2 ≤ ε * n := by
    rw [mul_comm]; exact (div_le_iff₀ he).mp hn'
  have hs : (slots n : ℝ) + n = (n : ℝ)^2 := by exact_mod_cast slots_add n
  unfold floorContent
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right he' (sq_nonneg (n:ℝ))]

theorem logarithmic_bound {n h : ℕ} {ε : ℝ} (hn : 1 ≤ n) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hh : (h : ℝ) ≤ (1/2-ε)*n*log n)
    (hf : (1-ε)*(n:ℝ)^2 ≤ floorContent (slots n) h)
    (hb : (h:ℝ) ≤ floorContent (slots n) h) :
    ceiling (slots n) n h ≤ 2 * (n:ℝ)^(1/2-ε/2) := by
  let t := floorContent (slots n) h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < t := lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hf
  have hc : 1/2 ≤ correction (slots n) h := by
    change 1/2 ≤ 1 - (h:ℝ)^2 / (4*t^2)
    have hs : (h:ℝ)^2 / (4*t^2) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show (h:ℝ) ≤ t from hb]
    linarith
  have hl := Real.log_nonneg hn'
  have hu : (h:ℝ) * ((n:ℝ)/t) ≤ log n * (1/2-ε/2) := by
    rw [← mul_div_assoc,div_le_iff₀ ht]
    refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n:ℝ))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (mul_nonneg hl (by linarith)))
    nlinarith only [mul_nonneg (sq_nonneg ε) (mul_nonneg (sq_nonneg (n:ℝ)) hl)]
  apply (div_le_iff₀ (by linarith : 0 < correction (slots n) h)).mpr
  calc
    _ ≤ Real.exp ((n:ℝ)/t)^h := pow_le_pow_left₀ (by change 0 ≤ 1+(n:ℝ)/t; positivity)
      (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ ≤ (n:ℝ)^(1/2-ε/2) := by
      rw [← Real.exp_nat_mul,Real.rpow_def_of_pos (by positivity)]
      exact Real.exp_le_exp.mpr hu
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ (n:ℝ)^(1/2-ε/2) by positivity)]


theorem log_decay {h : ℕ → ℕ} {ε : ℝ} (he : 0 < ε)
    (hh : ∀ᶠ n : ℕ in atTop, (h n : ℝ) ≤ (1/2-ε)*n*log n) :
    Tendsto (fun n => (Band.central n : ℝ) * ceiling (slots n) n (h n) / 2^(n-1))
      atTop (𝓝 0) := by
  let e := min ε (1/2)
  have he₀ : 0 < e := lt_min he (by norm_num)
  have he₁ : e ≤ 1/2 := min_le_right _ _
  have he₂ : ∀ᶠ n : ℕ in atTop, (h n : ℝ) ≤ (1/2-e)*n*log n := by
    filter_upwards [hh,eventually_ge_atTop 1] with n hn hn'
    exact hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (min_le_left _ _) _) (by positivity)) (log_nonneg (by exact_mod_cast hn')))
  have hl := ((tendsto_rpow_neg_atTop (by positivity : 0 < e/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 8
  rw [mul_zero] at hl
  have aux := log_control he₀ he₁ he₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [aux,eventually_ge_atTop 1] with n ha hn
    have ht : 0 < floorContent (slots n) (h n) :=
      lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) ha.1
    have hc : 0 < correction (slots n) (h n) := by
      unfold correction
      rw [sub_pos,div_lt_one (by positivity)]
      nlinarith [ha.2]
    unfold ceiling
    positivity
  filter_upwards [aux,he₂,eventually_ge_atTop 1] with n ha hh' hn
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hc : ((n:ℝ)+1) * (Band.central n : ℝ)^2 ≤ 2 * ((2:ℝ)^n)^2 := by
    exact_mod_cast Band.central_decay' n
  have hs : (Band.central n : ℝ) * √(n:ℝ) ≤ 2 * (2:ℝ)^n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hpos.le]
    nlinarith [sq_nonneg (Band.central n:ℝ)]
  rw [show (2:ℝ)^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hn]] at hs
  apply (div_le_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left (logarithmic_bound hn he₀ he₁ hh' ha.1 ha.2)
    (Nat.cast_nonneg _)).trans ?_
  rw [sub_eq_add_neg,Real.rpow_add hpos,← Real.sqrt_eq_rpow]
  simp only [Function.comp_apply]
  nlinarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (n:ℝ)^(-(e/2)))]

end
end PermPaper4Barriers.Young
