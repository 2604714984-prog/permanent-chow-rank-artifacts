module

public import PermExit1P3C.NumericBase
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace PermExit1P3C

open scoped BigOperators

/-! ### Elementary `log` / `exp` / `rpow` absorption lemmas (zero free universes) -/

theorem log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hq : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hxpos _
  have hlog := Real.log_le_sub_one_of_pos hq
  rw [Real.log_rpow hxpos] at hlog
  linarith

theorem log_two_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlt : Real.exp ((1 : ℝ) / 2) < 2 := by
    have hpos := Real.exp_pos ((1 : ℝ) / 2)
    nlinarith
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  exact hlt

theorem nine_lt_exp_three : (9 : ℝ) < Real.exp 3 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  have hpow : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  linarith [show (9 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]

theorem rpow_quarter_ge_thousand {n : ℕ} (hn : 10 ^ 12 ≤ n) :
    (1000 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have h1 : ((1000 : ℝ) ^ (4 : ℕ)) ≤ (n : ℝ) := by
    have : 10 ^ 12 ≤ n := hn
    have hcast : ((10 ^ 12 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    norm_num at hcast ⊢
    exact hcast
  have hpos : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  by_contra hlt
  push Not at hlt
  have hpow : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) < (1000 : ℝ) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ hlt hpos (by norm_num)
  rw [h4] at hpow
  linarith

theorem rpow_quarter_sq_eq_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = Real.sqrt x := by
  rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  norm_num

theorem rpow_quarter_cube_eq_three_quarters {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((1 : ℝ) / 4) * Real.sqrt x = x ^ ((3 : ℝ) / 4) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
  norm_num

theorem rpow_quarter_mul_three_quarters {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) = x := by
  rw [← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
  norm_num

/-! ### Contract 9/25: `TWindowBounds` (8 fields, zero free universes) -/

/-- Contract 9/25: `TWindowBounds`. Unweighted endpoints, radii, aligned heads, cuts, and mass identity. -/
structure TWindowBounds (n : ℕ) : Type 0 where
  n3 : 3 ≤ n
  ends :
    let r := midR n
    (endDeg n .ordArm, endDeg n .tagArm) =
      (if n % 4 = 0 then (r - 1, r + 1)
       else if n % 4 = 1 then (r, r + 1)
       else if n % 4 = 2 then (r, r)
       else (r + 1, r)) ∧
    Odd (endDeg n .tagArm) ∧
    endDeg n .ordArm + endDeg n .tagArm = n ∧
    endDim n = Cbin n (endDeg n .ordArm) ∧
    endDim n = Cbin n (endDeg n .tagArm)
  radii : 0 < vRad n ∧ vRad n ≤ uRad n ∧ uRad n ≤ midR n
  heads : ∀ α : ArmT,
    2 ≤ headDeg n α ∧
    headDeg n α ≤ narrowHeadDeg n α ∧
    narrowHeadDeg n α ≤ endDeg n α ∧
    (7 : ℝ) / 16 ≤ ((n - headDeg n α : ℕ) : ℝ) / (n : ℝ) ∧
    ((n - headDeg n α : ℕ) : ℝ) / (n : ℝ) ≤ 9 / 16
  last : ∀ α : ArmT,
    lastSrc n α + 2 = endDeg n α ∧
    5 ≤ lastSrc n α ∧
    headDeg n α + 2 ≤ lastSrc n α ∧
    lastSrc n α + 5 ≤ n ∧
    lastSrc n α ≤ midR n - 1
  cut :
    1 ≤ tCut n ∧
    tCut n ≤ cutDeg n .ordArm ∧
    tCut n ≤ cutDeg n .tagArm ∧
    ∀ α : ArmT, cutDeg n α ≤ headDeg n α
  source : ∀ α : ArmT, ∀ j : ℕ,
    headDeg n α ≤ j → j ≤ lastSrc n α → j % 2 = endDeg n α % 2 →
    |(j : ℝ) - (n : ℝ) / 2| ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 4) + 2 ∧
    |((n - j - 2 : ℕ) : ℝ) - (n : ℝ) / 2| ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 4) + 4
  mass :
    0 < endDim n ∧
    endDim n ≤ G n ∧
    (∑ α : ArmT, ∑ j ∈ armSources n α, Cbin n j) + endDim n = G n

/-- Concrete constructor of `TWindowBounds n` for every `n ≥ 10 ^ 12`. -/
noncomputable def mkTWindowBounds (n : ℕ) (hn : 10 ^ 12 ≤ n) : TWindowBounds n := by
  have hn3 : 3 ≤ n := by omega
  have hnr : (1000 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := rpow_quarter_ge_thousand hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hq_nn : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h34_le : 4 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (n : ℝ) / 250 := by
    have hmul := rpow_quarter_mul_three_quarters (Nat.cast_nonneg n)
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) ((3 : ℝ) / 4)]
  have hu_le_real : (uRad n : ℝ) ≤ (n : ℝ) / 250 + 1 := by
    have hceil : (uRad n : ℝ) < 4 * (n : ℝ) ^ ((3 : ℝ) / 4) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hu_le_nat : uRad n ≤ n / 200 := by
    have hreal : (uRad n : ℝ) ≤ (n : ℝ) / 200 := by
      have : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmul : ((uRad n * 200 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; linarith
    have hnat : uRad n * 200 ≤ n := by exact_mod_cast hmul
    omega
  have hv_ge_100 : 100 ≤ vRad n := by
    by_contra hlt
    push Not at hlt
    have hle99 : vRad n ≤ 99 := by omega
    unfold vRad at hle99
    have hceil := Nat.le_ceil (Real.sqrt ((20 : ℝ) * (n : ℝ) * Real.log (n : ℝ)))
    have hle99R : Real.sqrt ((20 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ≤ 99 := by
      exact le_trans hceil (by exact_mod_cast hle99)
    have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
      linarith [Real.exp_one_lt_d9]
    have hsq : ((99 : ℝ)) ^ 2 < 20 * (n : ℝ) * Real.log (n : ℝ) := by
      have h12 : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hsq2 : 20 * (n : ℝ) * Real.log (n : ℝ) ≤ (99 : ℝ) ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) hle99R
      rw [Real.mul_self_sqrt (by positivity)] at this
      linarith
    linarith
  have hv_pos : 0 < vRad n := by omega
  have hv_le_u : vRad n ≤ uRad n := by
    unfold vRad uRad
    apply Nat.ceil_mono
    have hlog := log_le_four_rpow_quarter hn1
    have hsq_le : 20 * (n : ℝ) * Real.log (n : ℝ) ≤ (4 * (n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 := by
      have hpow : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), Real.sqrt_eq_rpow,
          ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
        norm_num
      have hsqrt_ge : 1000 * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (n : ℝ) := by
        rw [← rpow_quarter_sq_eq_sqrt (Nat.cast_nonneg n)]
        nlinarith
      calc 20 * (n : ℝ) * Real.log (n : ℝ)
          ≤ 20 * (n : ℝ) * (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr
        _ = 80 * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) := by ring
        _ ≤ 16 * (n : ℝ) * Real.sqrt (n : ℝ) := by nlinarith
        _ = (4 * (n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 := by rw [mul_pow, hpow]; ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
  have hend_range : ∀ α : ArmT, midR n - 1 ≤ endDeg n α ∧ endDeg n α ≤ midR n + 1 := by
    intro α
    unfold endDeg midR
    have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> cases α <;> simp [h] <;> omega
  have hlast_le_r1 : ∀ α : ArmT, lastSrc n α ≤ midR n - 1 := by
    intro α
    have := hend_range α
    unfold lastSrc
    omega
  refine
    { n3 := hn3
      ends := by
        refine ⟨?_, endDeg_tag_odd n hn3, endDeg_add n hn3, rfl, (endDim_eq n hn3 .tagArm).symm⟩
        unfold endDeg midR
        have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hmod with h | h | h | h <;> simp [h]
      radii := ⟨hv_pos, hv_le_u, by unfold midR; omega⟩
      heads := fun α => by
        have h1 := alignUp_le (midR n - uRad n) (endDeg n α)
        have h2 := alignUp_le (midR n - vRad n) (endDeg n α)
        have h3 := alignUp_mono (target := endDeg n α) (show midR n - uRad n ≤ midR n - vRad n by omega)
        have he := hend_range α
        have hs_lo : midR n - uRad n ≤ headDeg n α := h1.1
        have hs_hi : headDeg n α ≤ midR n - uRad n + 1 := h1.2
        have hns_lo : 7 * n ≤ (n - headDeg n α) * 16 := by unfold midR at *; omega
        have hns_hi : (n - headDeg n α) * 16 ≤ 9 * n := by unfold midR at *; omega
        refine ⟨by unfold headDeg midR at *; omega, h3, by unfold narrowHeadDeg midR at *; omega, ?_, ?_⟩
        · rw [div_le_div_iff₀ (by norm_num) hn_pos]
          exact_mod_cast hns_lo
        · rw [div_le_div_iff₀ hn_pos (by norm_num)]
          exact_mod_cast hns_hi
      last := fun α => by
        have he := hend_range α
        have h1 := alignUp_le (midR n - uRad n) (endDeg n α)
        unfold lastSrc headDeg midR at *
        refine ⟨by omega, by omega, by omega, by omega, by omega⟩
      cut := by
        refine ⟨by unfold tCut; omega, (alignUp_le _ _).1, (alignUp_le _ _).1, fun α => ?_⟩
        have h1 := alignUp_le (tCut n) (endDeg n α)
        have h2 := alignUp_le (midR n - uRad n) (endDeg n α)
        unfold cutDeg headDeg tCut midR at *
        omega
      source := fun α j hlo hhi _ => by
        have hs1 := alignUp_le (midR n - uRad n) (endDeg n α)
        have hu_lt : (uRad n : ℝ) < 4 * (n : ℝ) ^ ((3 : ℝ) / 4) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hr_le : (midR n : ℝ) ≤ (n : ℝ) / 2 := by
          have : 2 * midR n ≤ n := by unfold midR; omega
          have hcast : (2 : ℝ) * (midR n : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have hr_ge : (n : ℝ) / 2 - 1 ≤ (midR n : ℝ) := by
          have : n ≤ 2 * midR n + 1 := by unfold midR; omega
          have hcast : (n : ℝ) ≤ 2 * (midR n : ℝ) + 1 := by exact_mod_cast this
          linarith
        have hj_ge_nat : midR n - uRad n ≤ j := le_trans hs1.1 hlo
        have hj_le_nat : j ≤ midR n - 1 := le_trans hhi (hlast_le_r1 α)
        have hj_ge : (midR n : ℝ) - (uRad n : ℝ) ≤ (j : ℝ) := by
          have : midR n ≤ j + uRad n := by omega
          have hcast : (midR n : ℝ) ≤ (j : ℝ) + (uRad n : ℝ) := by exact_mod_cast this
          linarith
        have hj_le : (j : ℝ) ≤ (midR n : ℝ) := by
          exact_mod_cast (show j ≤ midR n by omega)
        have hj_le_n2 : j + 2 ≤ n := by unfold midR at *; omega
        have hnj : ((n - j - 2 : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) - 2 := by
          have h1 : n - j - 2 + j + 2 = n := by omega
          have hcast : ((n - j - 2 : ℕ) : ℝ) + (j : ℝ) + 2 = (n : ℝ) := by exact_mod_cast h1
          linarith
        constructor
        · rw [abs_le]
          constructor <;> linarith [Real.rpow_nonneg (Nat.cast_nonneg n) ((3 : ℝ) / 4)]
        · rw [hnj, abs_le]
          constructor <;> linarith [Real.rpow_nonneg (Nat.cast_nonneg n) ((3 : ℝ) / 4)]
      mass := by
        have hmass := armSources_mass n hn3
        exact ⟨endDim_pos n hn3, by omega, hmass⟩ }

theorem eventually_TWindowBounds : ∃ N ≥ 3, ∀ n ≥ N, Nonempty (TWindowBounds n) :=
  ⟨10 ^ 12, by norm_num, fun n hn => ⟨mkTWindowBounds n hn⟩⟩

/-! ### Contract 10/25: `TBoardScale` (4 fields, zero free universes) -/

/-- Contract 10/25: `TBoardScale`. Two-arm board scales, primary binomial bound, and `200 n^2 ≤ exp(8 √n)`. -/
structure TBoardScale (n : ℕ) : Type 0 where
  window : TWindowBounds n
  each : ∀ α : ArmT, BoardScale n (lastSrc n α) (endDeg n α)
  primary : ∀ α : ArmT,
    n - lastSrc n α = endDeg n α.other + 2 ∧
    Cbin n (midR n) * endDim n ≤ 4 * (Cbin n (lastSrc n α)) ^ 2
  absorb : (200 : ℝ) * (n : ℝ) ^ 2 ≤ Real.exp (8 * Real.sqrt (n : ℝ))

theorem nat_choose_step_down (n k : ℕ) (hk : k ≤ n) :
    Nat.choose (n - 1) k * n = Nat.choose n k * (n - k) := by
  cases n with
  | zero => simp
  | succ m =>
    by_cases hkm : k ≤ m
    · have h2 : Nat.choose m k * (m + 1) = Nat.choose (m + 1) k * (m + 1 - k) := by
        have hsymm_l : Nat.choose m k = Nat.choose m (m - k) := (Nat.choose_symm hkm).symm
        have hsymm_r : Nat.choose (m + 1) k = Nat.choose (m + 1) (m + 1 - k) :=
          (Nat.choose_symm hk).symm
        have hadd := Nat.add_one_mul_choose_eq m (m - k)
        have hsub2 : m - k + 1 = m + 1 - k := by omega
        rw [hsub2] at hadd
        rw [hsymm_l, hsymm_r]
        linarith
      simpa using h2
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      simp

theorem nat_choose_step_both (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Nat.choose (n - 1) (k - 1) * n = Nat.choose n k * k := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨j, rfl⟩
  have h := Nat.add_one_mul_choose_eq m j
  simpa [mul_comm] using h

theorem choose_mid_le_two_step (n p : ℕ) (hn : 100 ≤ n) (hp1 : n / 2 - 3 ≤ p) (hp2 : p ≤ n / 2 - 1) :
    Nat.choose n (p + 2) ≤ 2 * Nat.choose n p ∧ Nat.choose n p ≤ Nat.choose n (p + 2) := by
  have h1 : Nat.choose n p * (n - p) = Nat.choose n (p + 1) * (p + 1) :=
    (Nat.choose_succ_right_eq n p).symm
  have h2 : Nat.choose n (p + 1) * (n - (p + 1)) = Nat.choose n (p + 2) * (p + 2) :=
    (Nat.choose_succ_right_eq n (p + 1)).symm
  have hprod : Nat.choose n p * (n - p) * (n - (p + 1)) =
      Nat.choose n (p + 2) * (p + 1) * (p + 2) := by
    calc Nat.choose n p * (n - p) * (n - (p + 1))
        = Nat.choose n (p + 1) * (p + 1) * (n - (p + 1)) := by rw [h1]
      _ = Nat.choose n (p + 1) * (n - (p + 1)) * (p + 1) := by ring
      _ = Nat.choose n (p + 2) * (p + 2) * (p + 1) := by rw [h2]
      _ = Nat.choose n (p + 2) * (p + 1) * (p + 2) := by ring
  have hup : (n - p) * (n - (p + 1)) ≤ 2 * ((p + 1) * (p + 2)) := by
    have hp47 : 47 ≤ p := by omega
    have ha : n - p ≤ p + 7 := by omega
    have hb : n - (p + 1) ≤ p + 6 := by omega
    have hmul : (n - p) * (n - (p + 1)) ≤ (p + 7) * (p + 6) := Nat.mul_le_mul ha hb
    nlinarith
  have hlo : (p + 1) * (p + 2) ≤ (n - p) * (n - (p + 1)) := by
    have ha : p + 2 ≤ n - p := by omega
    have hb : p + 1 ≤ n - (p + 1) := by omega
    calc (p + 1) * (p + 2) = (p + 2) * (p + 1) := mul_comm _ _
      _ ≤ (n - p) * (n - (p + 1)) := Nat.mul_le_mul ha hb
  constructor
  · have hmul : Nat.choose n (p + 2) * ((p + 1) * (p + 2)) ≤
        (2 * Nat.choose n p) * ((p + 1) * (p + 2)) := by
      calc Nat.choose n (p + 2) * ((p + 1) * (p + 2))
          = Nat.choose n p * ((n - p) * (n - (p + 1))) := by linarith [hprod]
        _ ≤ Nat.choose n p * (2 * ((p + 1) * (p + 2))) := Nat.mul_le_mul_left _ hup
        _ = (2 * Nat.choose n p) * ((p + 1) * (p + 2)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  · have hmul : Nat.choose n p * ((p + 1) * (p + 2)) ≤
        Nat.choose n (p + 2) * ((p + 1) * (p + 2)) := by
      calc Nat.choose n p * ((p + 1) * (p + 2))
          ≤ Nat.choose n p * ((n - p) * (n - (p + 1))) := Nat.mul_le_mul_left _ hlo
        _ = Nat.choose n (p + 2) * ((p + 1) * (p + 2)) := by linarith [hprod]
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)

theorem choose_midR_le_two_lastSrc (n p : ℕ) (hn : 100 ≤ n) (hp1 : n / 2 - 3 ≤ p) (hp2 : p ≤ n / 2 - 1) :
    Nat.choose n (n / 2) ≤ 2 * Nat.choose n p := by
  have hstep : ∀ k, n / 2 - 3 ≤ k → k < n / 2 →
      Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := by
    intro k _ _; exact Nat.choose_succ_right_eq n k
  have h1 : ∀ k, n / 2 - 3 ≤ k → k < n / 2 →
      4 * Nat.choose n (k + 1) ≤ 5 * Nat.choose n k := by
    intro k hk1 hk2
    have hs := hstep k hk1 hk2
    have hineq : 4 * (n - k) ≤ 5 * (k + 1) := by omega
    have hmul : (4 * Nat.choose n (k + 1)) * (k + 1) ≤ (5 * Nat.choose n k) * (k + 1) := by
      calc (4 * Nat.choose n (k + 1)) * (k + 1)
          = 4 * (Nat.choose n (k + 1) * (k + 1)) := by ring
        _ = 4 * (Nat.choose n k * (n - k)) := by rw [hs]
        _ = Nat.choose n k * (4 * (n - k)) := by ring
        _ ≤ Nat.choose n k * (5 * (k + 1)) := Nat.mul_le_mul_left _ hineq
        _ = (5 * Nat.choose n k) * (k + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hcases : p = n / 2 - 1 ∨ p = n / 2 - 2 ∨ p = n / 2 - 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · have ha := h1 (n / 2 - 1) (by omega) (by omega)
    have hEq : n / 2 - 1 + 1 = n / 2 := by omega
    rw [hEq] at ha; omega
  · have ha := h1 (n / 2 - 2) (by omega) (by omega)
    have hb := h1 (n / 2 - 1) (by omega) (by omega)
    have hEq1 : n / 2 - 2 + 1 = n / 2 - 1 := by omega
    have hEq2 : n / 2 - 1 + 1 = n / 2 := by omega
    rw [hEq1] at ha; rw [hEq2] at hb; omega
  · have ha := h1 (n / 2 - 3) (by omega) (by omega)
    have hb := h1 (n / 2 - 2) (by omega) (by omega)
    have hc := h1 (n / 2 - 1) (by omega) (by omega)
    have hEq1 : n / 2 - 3 + 1 = n / 2 - 2 := by omega
    have hEq2 : n / 2 - 2 + 1 = n / 2 - 1 := by omega
    have hEq3 : n / 2 - 1 + 1 = n / 2 := by omega
    rw [hEq1] at ha; rw [hEq2] at hb; rw [hEq3] at hc; omega

/-- Concrete constructor of `TBoardScale n` for every `n ≥ 10 ^ 12`. -/
noncomputable def mkTBoardScale (n : ℕ) (hn : 10 ^ 12 ≤ n) : TBoardScale n := by
  let W := mkTWindowBounds n hn
  have hsqrt_le : Nat.sqrt n ≤ n / 100000 := by
    by_contra h
    push Not at h
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hdiv : 10 ^ 7 ≤ n / 100000 := by omega
    have hmul : (n / 100000) * 100000 + 100000 ≥ n := by omega
    nlinarith
  have hsqrt_pos : 1 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]; omega
  refine
    { window := W
      each := fun α => by
        set p := lastSrc n α
        set ℓ := endDeg n α
        have hp_range : n / 2 - 3 ≤ p ∧ p ≤ n / 2 - 1 := by
          have hl := W.last α
          have h1 : p + 2 = ℓ := hl.1
          have h2 : p ≤ midR n - 1 := hl.2.2.2.2
          have hlo : midR n - 1 ≤ ℓ := by
            unfold ℓ endDeg midR
            have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
            rcases hmod with h | h | h | h <;> cases α <;> simp [h] <;> omega
          unfold midR at *; omega
        have hp2ℓ : p + 2 = ℓ := (W.last α).1
        have hch_pos : 0 < Cbin n p := Nat.choose_pos (by omega)
        refine
          { degrees := ⟨hp2ℓ, by omega, by omega⟩
            short := fun g hg => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hg
              rcases hg with rfl | rfl | rfl
              · have hs := nat_choose_step_both n p (by omega) (by omega)
                have : 100 * p > n := by omega
                have hmul : (100 * Nat.choose (n - 1) (p - 1)) * n > Cbin n p * n := by
                  calc (100 * Nat.choose (n - 1) (p - 1)) * n
                      = 100 * (Nat.choose (n - 1) (p - 1) * n) := by ring
                    _ = 100 * (Nat.choose n p * p) := by rw [hs]
                    _ = Cbin n p * (100 * p) := by unfold Cbin; ring
                    _ > Cbin n p * n := Nat.mul_lt_mul_of_pos_left this hch_pos
                exact Nat.lt_of_mul_lt_mul_right hmul
              · have hs1 := nat_choose_step_both n p (by omega) (by omega)
                have hs2 := nat_choose_step_down (n - 1) (p - 1) (by omega)
                have hEq : n - 1 - 1 = n - 2 := by omega
                rw [hEq] at hs2
                have hgt : 100 * p * (n - p) > n * (n - 1) := by
                  have ha : n - 7 ≤ 2 * p := by omega
                  have hb : n ≤ 2 * (n - p) := by omega
                  have h4 : (n - 7) * n ≤ 4 * (p * (n - p)) := by
                    calc (n - 7) * n ≤ (2 * p) * (2 * (n - p)) := Nat.mul_le_mul ha hb
                      _ = 4 * (p * (n - p)) := by ring
                  have h25 : n - 1 < 25 * (n - 7) := by omega
                  have hmul1 : n * (n - 1) < 25 * ((n - 7) * n) := by
                    calc n * (n - 1) < n * (25 * (n - 7)) := Nat.mul_lt_mul_of_pos_left h25 (by omega)
                      _ = 25 * ((n - 7) * n) := by ring
                  have hmul2 : 25 * ((n - 7) * n) ≤ 100 * p * (n - p) := by
                    calc 25 * ((n - 7) * n) ≤ 25 * (4 * (p * (n - p))) := Nat.mul_le_mul_left 25 h4
                      _ = 100 * p * (n - p) := by ring
                  exact lt_of_lt_of_le hmul1 hmul2
                have hmul : (100 * Nat.choose (n - 2) (p - 1)) * (n * (n - 1)) >
                    Cbin n p * (n * (n - 1)) := by
                  have hsub : n - 1 - (p - 1) = n - p := by omega
                  rw [hsub] at hs2
                  calc (100 * Nat.choose (n - 2) (p - 1)) * (n * (n - 1))
                      = 100 * (Nat.choose (n - 2) (p - 1) * (n - 1)) * n := by ring
                    _ = 100 * (Nat.choose (n - 1) (p - 1) * (n - p)) * n := by rw [hs2]
                    _ = 100 * (Nat.choose (n - 1) (p - 1) * n) * (n - p) := by ring
                    _ = 100 * (Nat.choose n p * p) * (n - p) := by rw [hs1]
                    _ = Cbin n p * (100 * p * (n - p)) := by unfold Cbin; ring
                    _ > Cbin n p * (n * (n - 1)) := Nat.mul_lt_mul_of_pos_left hgt hch_pos
                exact Nat.lt_of_mul_lt_mul_right hmul
              · have hs1 := nat_choose_step_both n p (by omega) (by omega)
                have hs2 := nat_choose_step_down (n - 1) (p - 1) (by omega)
                have hs3 := nat_choose_step_down (n - 2) (p - 1) (by omega)
                have hEq2 : n - 1 - 1 = n - 2 := by omega
                have hEq3 : n - 2 - 1 = n - 3 := by omega
                have hsub2 : n - 1 - (p - 1) = n - p := by omega
                have hsub3 : n - 2 - (p - 1) = n - p - 1 := by omega
                rw [hEq2, hsub2] at hs2
                rw [hEq3, hsub3] at hs3
                have hgt : 100 * p * (n - p) * (n - p - 1) > n * (n - 1) * (n - 2) := by
                  have ha : n - 7 ≤ 2 * p := by omega
                  have hb : n ≤ 2 * (n - p) := by omega
                  have hc : n - 2 ≤ 2 * (n - p - 1) := by omega
                  have h8 : (n - 7) * n * (n - 2) ≤ 8 * (p * (n - p) * (n - p - 1)) := by
                    calc (n - 7) * n * (n - 2)
                        ≤ (2 * p) * (2 * (n - p)) * (2 * (n - p - 1)) :=
                            Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
                      _ = 8 * (p * (n - p) * (n - p - 1)) := by ring
                  have h12 : n - 1 < 12 * (n - 7) := by omega
                  have hmul1 : n * (n - 1) * (n - 2) < 12 * ((n - 7) * n * (n - 2)) := by
                    have hpos : 0 < n * (n - 2) := Nat.mul_pos (by omega) (by omega)
                    calc n * (n - 1) * (n - 2)
                        = (n - 1) * (n * (n - 2)) := by ring
                      _ < (12 * (n - 7)) * (n * (n - 2)) := Nat.mul_lt_mul_of_pos_right h12 hpos
                      _ = 12 * ((n - 7) * n * (n - 2)) := by ring
                  have hmul2 : 12 * ((n - 7) * n * (n - 2)) ≤ 100 * p * (n - p) * (n - p - 1) := by
                    calc 12 * ((n - 7) * n * (n - 2))
                        ≤ 12 * (8 * (p * (n - p) * (n - p - 1))) := Nat.mul_le_mul_left 12 h8
                      _ = 96 * (p * (n - p) * (n - p - 1)) := by ring
                      _ ≤ 100 * (p * (n - p) * (n - p - 1)) := Nat.mul_le_mul_right _ (by omega)
                      _ = 100 * p * (n - p) * (n - p - 1) := by ring
                  exact lt_of_lt_of_le hmul1 hmul2
                have hmul : (100 * Nat.choose (n - 3) (p - 1)) * (n * (n - 1) * (n - 2)) >
                    Cbin n p * (n * (n - 1) * (n - 2)) := by
                  calc (100 * Nat.choose (n - 3) (p - 1)) * (n * (n - 1) * (n - 2))
                      = 100 * (Nat.choose (n - 3) (p - 1) * (n - 2)) * (n * (n - 1)) := by ring
                    _ = 100 * (Nat.choose (n - 2) (p - 1) * (n - p - 1)) * (n * (n - 1)) := by rw [hs3]
                    _ = 100 * (Nat.choose (n - 2) (p - 1) * (n - 1)) * (n * (n - p - 1)) := by ring
                    _ = 100 * (Nat.choose (n - 1) (p - 1) * (n - p)) * (n * (n - p - 1)) := by rw [hs2]
                    _ = 100 * (Nat.choose (n - 1) (p - 1) * n) * ((n - p) * (n - p - 1)) := by ring
                    _ = 100 * (Nat.choose n p * p) * ((n - p) * (n - p - 1)) := by rw [hs1]
                    _ = Cbin n p * (100 * p * (n - p) * (n - p - 1)) := by unfold Cbin; ring
                    _ > Cbin n p * (n * (n - 1) * (n - 2)) := Nat.mul_lt_mul_of_pos_left hgt hch_pos
                exact Nat.lt_of_mul_lt_mul_right hmul
            products := fun e he => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at he
              have hstep_all : ∀ k, k ≤ 5 →
                  Nat.choose (n - k) p * (∏ i ∈ Finset.range k, (n - i)) =
                    Cbin n p * (∏ i ∈ Finset.range k, (n - p - i)) := by
                intro k hk
                induction k with
                | zero => simp [Cbin]
                | succ m ih =>
                  have ihm := ih (by omega)
                  have hd := nat_choose_step_down (n - m) p (by omega)
                  have hsub1 : n - m - 1 = n - (m + 1) := by omega
                  have hsub2 : n - m - p = n - p - m := by omega
                  rw [hsub1, hsub2] at hd
                  rw [Finset.prod_range_succ, Finset.prod_range_succ]
                  calc Nat.choose (n - (m + 1)) p * ((∏ i ∈ Finset.range m, (n - i)) * (n - m))
                      = (Nat.choose (n - (m + 1)) p * (n - m)) * (∏ i ∈ Finset.range m, (n - i)) := by ring
                    _ = (Nat.choose (n - m) p * (n - p - m)) * (∏ i ∈ Finset.range m, (n - i)) := by rw [hd]
                    _ = (Nat.choose (n - m) p * (∏ i ∈ Finset.range m, (n - i))) * (n - p - m) := by ring
                    _ = (Cbin n p * (∏ i ∈ Finset.range m, (n - p - i))) * (n - p - m) := by rw [ihm]
                    _ = Cbin n p * ((∏ i ∈ Finset.range m, (n - p - i)) * (n - p - m)) := by ring
              rcases he with rfl | rfl
              · have hs := hstep_all 3 (by omega)
                have hge : 100 * (∏ i ∈ Finset.range 3, (n - p - i)) ≥
                    2 * (∏ i ∈ Finset.range 3, (n - i)) := by
                  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero]
                  have h1 : n ≤ 2 * (n - p) := by omega
                  have h2 : n - 1 ≤ 2 * (n - p - 1) := by omega
                  have h3 : n - 2 ≤ 2 * (n - p - 2) := by omega
                  have hmul1 : n * (n - 1) * (n - 2) ≤ 8 * ((n - p) * (n - p - 1) * (n - p - 2)) := by
                    calc n * (n - 1) * (n - 2)
                        ≤ (2 * (n - p)) * (2 * (n - p - 1)) * (2 * (n - p - 2)) :=
                            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
                      _ = 8 * ((n - p) * (n - p - 1) * (n - p - 2)) := by ring
                  calc 2 * (n * (n - 1) * (n - 2))
                      ≤ 2 * (8 * ((n - p) * (n - p - 1) * (n - p - 2))) := Nat.mul_le_mul_left 2 hmul1
                    _ = 16 * ((n - p) * (n - p - 1) * (n - p - 2)) := by ring
                    _ ≤ 100 * ((n - p) * (n - p - 1) * (n - p - 2)) := Nat.mul_le_mul_right _ (by omega)
                have hpos_den : 0 < ∏ i ∈ Finset.range 3, (n - i) := by
                  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero]
                  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
                have hmul : (2 * Cbin n p) * (∏ i ∈ Finset.range 3, (n - i)) ≤
                    (100 * Nat.choose (n - 3) p) * (∏ i ∈ Finset.range 3, (n - i)) := by
                  calc (2 * Cbin n p) * (∏ i ∈ Finset.range 3, (n - i))
                      = Cbin n p * (2 * (∏ i ∈ Finset.range 3, (n - i))) := by ring
                    _ ≤ Cbin n p * (100 * (∏ i ∈ Finset.range 3, (n - p - i))) := Nat.mul_le_mul_left _ hge
                    _ = 100 * (Cbin n p * (∏ i ∈ Finset.range 3, (n - p - i))) := by ring
                    _ = 100 * (Nat.choose (n - 3) p * (∏ i ∈ Finset.range 3, (n - i))) := by rw [← hs]
                    _ = (100 * Nat.choose (n - 3) p) * (∏ i ∈ Finset.range 3, (n - i)) := by ring
                exact Nat.le_of_mul_le_mul_right hmul hpos_den
              · have hs := hstep_all 5 (by omega)
                have hge : 100 * (∏ i ∈ Finset.range 5, (n - p - i)) ≥
                    2 * (∏ i ∈ Finset.range 5, (n - i)) := by
                  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero]
                  have h0 : 99 * n ≤ 200 * (n - p) := by omega
                  have h1 : 99 * (n - 1) ≤ 200 * (n - p - 1) := by omega
                  have h2 : 99 * (n - 2) ≤ 200 * (n - p - 2) := by omega
                  have h3 : 99 * (n - 3) ≤ 200 * (n - p - 3) := by omega
                  have h4 : 99 * (n - 4) ≤ 200 * (n - p - 4) := by omega
                  have hmul1 : 99 ^ 5 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4)) ≤
                      200 ^ 5 * ((n - p) * (n - p - 1) * (n - p - 2) * (n - p - 3) * (n - p - 4)) := by
                    calc 99 ^ 5 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4))
                        = (99 * n) * (99 * (n - 1)) * (99 * (n - 2)) * (99 * (n - 3)) * (99 * (n - 4)) := by ring
                      _ ≤ (200 * (n - p)) * (200 * (n - p - 1)) * (200 * (n - p - 2)) *
                            (200 * (n - p - 3)) * (200 * (n - p - 4)) :=
                          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3) h4
                      _ = 200 ^ 5 * ((n - p) * (n - p - 1) * (n - p - 2) * (n - p - 3) * (n - p - 4)) := by ring
                  have hbig : 200 ^ 5 * (2 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4))) ≤
                      200 ^ 5 * (100 * ((n - p) * (n - p - 1) * (n - p - 2) * (n - p - 3) * (n - p - 4))) := by
                    have hc : 2 * 200 ^ 5 ≤ 100 * 99 ^ 5 := by norm_num
                    calc 200 ^ 5 * (2 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4)))
                        = (2 * 200 ^ 5) * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4)) := by ring
                      _ ≤ (100 * 99 ^ 5) * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4)) :=
                          Nat.mul_le_mul_right _ hc
                      _ = 100 * (99 ^ 5 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4))) := by ring
                      _ ≤ 100 * (200 ^ 5 * ((n - p) * (n - p - 1) * (n - p - 2) * (n - p - 3) * (n - p - 4))) :=
                          Nat.mul_le_mul_left 100 hmul1
                      _ = 200 ^ 5 * (100 * ((n - p) * (n - p - 1) * (n - p - 2) * (n - p - 3) * (n - p - 4))) := by ring
                  exact Nat.le_of_mul_le_mul_left hbig (by norm_num)
                have hpos_den : 0 < ∏ i ∈ Finset.range 5, (n - i) := by
                  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero]
                  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
                have hmul : (2 * Cbin n p) * (∏ i ∈ Finset.range 5, (n - i)) ≤
                    (100 * Nat.choose (n - 5) p) * (∏ i ∈ Finset.range 5, (n - i)) := by
                  calc (2 * Cbin n p) * (∏ i ∈ Finset.range 5, (n - i))
                      = Cbin n p * (2 * (∏ i ∈ Finset.range 5, (n - i))) := by ring
                    _ ≤ Cbin n p * (100 * (∏ i ∈ Finset.range 5, (n - p - i))) := Nat.mul_le_mul_left _ hge
                    _ = 100 * (Cbin n p * (∏ i ∈ Finset.range 5, (n - p - i))) := by ring
                    _ = 100 * (Nat.choose (n - 5) p * (∏ i ∈ Finset.range 5, (n - i))) := by rw [← hs]
                    _ = (100 * Nat.choose (n - 5) p) * (∏ i ∈ Finset.range 5, (n - i)) := by ring
                exact Nat.le_of_mul_le_mul_right hmul hpos_den
            inject := by
              have hq1 : n / 4 ≤ n - p - 1 := by omega
              have hq2 : n / 4 ≤ n - p := by omega
              have hq3 : 1000 ≤ n / 4 := by omega
              have hq4 : n ≤ 4 * (n / 4) + 4 := by omega
              exact ⟨by nlinarith, by nlinarith⟩
            board := by
              have hlt : n < (Nat.sqrt n + 1) ^ 2 := by
                have := Nat.lt_succ_sqrt n; nlinarith
              have hle : (Nat.sqrt n + 1) ^ 2 ≤ 4 * n := by
                have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
                nlinarith
              exact ⟨hlt, hle, by omega⟩
            hit := fun i hi => ⟨by omega, by omega⟩
            mass := by
              rw [← hp2ℓ]
              exact choose_mid_le_two_step n p (by omega) hp_range.1 (by omega)
            cost := by
              have h1 : 100 * n ^ 5 * (4 * n ^ 7 * (n ^ 4 + 1) + 3) ≤ 1000 * n ^ 16 := by
                have hge1 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
                have hge2 : 3 ≤ n ^ 11 := by
                  have : 3 ≤ n ^ 1 := by rw [pow_one]; omega
                  exact le_trans this (Nat.pow_le_pow_right (by omega) (by omega))
                calc 100 * n ^ 5 * (4 * n ^ 7 * (n ^ 4 + 1) + 3)
                    ≤ 100 * n ^ 5 * (4 * n ^ 7 * (n ^ 4 + n ^ 4) + n ^ 11) := by
                        apply Nat.mul_le_mul_left
                        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left hge1 _)) hge2
                  _ = 900 * n ^ 16 := by ring
                  _ ≤ 1000 * n ^ 16 := Nat.mul_le_mul_right _ (by omega)
              have h2 : 1000 * n ^ 16 ≤ n ^ 32 := by
                have h16 : 1000 ≤ n ^ 16 := by
                  have : 1000 ≤ n ^ 1 := by rw [pow_one]; omega
                  exact le_trans this (Nat.pow_le_pow_right (by omega) (by omega))
                calc 1000 * n ^ 16 ≤ n ^ 16 * n ^ 16 := Nat.mul_le_mul_right _ h16
                  _ = n ^ 32 := by rw [← pow_add]
              exact le_trans h1 h2 }
      primary := fun α => by
        have h1 := W.ends.2.2.1
        have h2 := (W.last α).1
        have h3 : endDeg n α + endDeg n α.other = n := by
          cases α
          · exact h1
          · rw [ArmT.other, add_comm]; exact h1
        refine ⟨by omega, ?_⟩
        have hp_range : n / 2 - 3 ≤ lastSrc n α ∧ lastSrc n α ≤ n / 2 - 1 := by
          have hl := W.last α
          have hlo : midR n - 1 ≤ endDeg n α := by
            unfold endDeg midR
            have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
            rcases hmod with h | h | h | h <;> cases α <;> simp [h] <;> omega
          unfold midR at *; omega
        have hcr : Cbin n (midR n) ≤ 2 * Cbin n (lastSrc n α) :=
          choose_midR_le_two_lastSrc n (lastSrc n α) (by omega) hp_range.1 hp_range.2
        have hd : endDim n ≤ 2 * Cbin n (lastSrc n α) := by
          rw [← endDim_eq n (by omega) α, ← h2]
          exact (choose_mid_le_two_step n (lastSrc n α) (by omega) hp_range.1 (by omega)).1
        calc Cbin n (midR n) * endDim n
            ≤ (2 * Cbin n (lastSrc n α)) * (2 * Cbin n (lastSrc n α)) := Nat.mul_le_mul hcr hd
          _ = 4 * (Cbin n (lastSrc n α)) ^ 2 := by ring
      absorb := by
        have hx : 0 ≤ 8 * Real.sqrt (n : ℝ) := by positivity
        have hexp := Real.sum_le_exp_of_nonneg hx 6
        have hterm : (8 * Real.sqrt (n : ℝ)) ^ 5 / ((5 : ℕ).factorial : ℝ) ≤
            ∑ i ∈ Finset.range 6, (8 * Real.sqrt (n : ℝ)) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i => (8 * Real.sqrt (n : ℝ)) ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) (by norm_num)
        have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        have hpow5 : (8 * Real.sqrt (n : ℝ)) ^ 5 = 32768 * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
          calc (8 * Real.sqrt (n : ℝ)) ^ 5
              = 32768 * ((Real.sqrt (n : ℝ) ^ 2) ^ 2 * Real.sqrt (n : ℝ)) := by ring
            _ = 32768 * (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by rw [hsq]; ring
        have hge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
          exact_mod_cast (show 1 ≤ n by omega)
        have hfact : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num
        have hcomp : (200 : ℝ) * (n : ℝ) ^ 2 ≤ (8 * Real.sqrt (n : ℝ)) ^ 5 / ((5 : ℕ).factorial : ℝ) := by
          rw [hpow5, hfact]
          nlinarith [sq_nonneg (n : ℝ)]
        exact le_trans hcomp (le_trans hterm hexp) }

theorem eventually_TBoardScale : ∃ N ≥ 3, ∀ n ≥ N, Nonempty (TBoardScale n) :=
  ⟨10 ^ 12, by norm_num, fun n hn => ⟨mkTBoardScale n hn⟩⟩

/-! ### Contract 11/25: `CrossEntropy` (11 fields, zero free universes, `C11`: `TailCoeff n C_{ℓ₀} < 1/4`) -/

/-- Width-`X` upper bound `M_a = choose(⌊0.562 n⌋ + a - 1, a)`. -/
def widthBinM (n : ℕ) : ℕ :=
  let a := tCut n
  let w := 562 * n / 1000
  Nat.choose (w + a - 1) a

/-- Normalized early-source weight `β_α = (d / C_{p_α}^2) * ∑_{j < t_α, aligned} C_j`. -/
noncomputable def betaArm (n : ℕ) (α : ArmT) : ℝ :=
  ((endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2)) *
    (∑ j ∈ earlySources n α, (Cbin n j : ℝ))

/-- Transfer factor `η = (2^(-n/50) + 8 n exp(-16 √n)) * L_n`. -/
noncomputable def etaCost (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ (-(n : ℝ) / 50) + 8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ))) *
    (L_n_cost n : ℝ)

/-- Contract 11/25: `CrossEntropy` (11 fields, zero free universes, `C11` strict `< 1/4` tail). -/
structure CrossEntropy (n : ℕ) : Type 0 where
  boards : TBoardScale n
  cut :
    let a := tCut n
    let w := 562 * n / 1000
    1 ≤ a ∧ a < n ∧ 1 ≤ w ∧ ((w + a : ℕ) : ℝ) / ((n - a : ℕ) : ℝ) < 4
  entropy :
    E_rat 1000 < (2 : ℚ) ^ 980 ∧
    (2 : ℚ) ^ 100 < (Q_rat 952) ^ 1000 ∧
    (Q_rat 952) ^ 1000 < (2 : ℚ) ^ 140 ∧
    (2 : ℚ) ^ 494 < (Q_rat 890) ^ 10 ∧
    (Q_rat 890) ^ 10 < (2 : ℚ) ^ 495
  rounding :
    let a := tCut n
    let w := 562 * n / 1000
    let r := midR n
    ∀ m ∈ ({n, w + a - 1, r + a - 1} : Finset ℕ),
      0 < a ∧ a < m ∧
      (2 : ℝ) ^ ((m : ℝ) * H2 ((a : ℝ) / (m : ℝ))) / ((m : ℝ) + 1) ≤ (Nat.choose m a : ℝ) ∧
      (Nat.choose m a : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * H2 ((a : ℝ) / (m : ℝ)))
  early : ∀ α : ArmT, betaArm n α ≤ (2 : ℝ) ^ (-(n : ℝ) / 50)
  middle :
    let a := tCut n
    (((G n + endDim n : ℕ) : ℝ) * (widthBinM n : ℝ) / ((Cbin n a : ℝ) ^ 2)) +
      (8 * (widthBinM n : ℝ) / (Cbin n a : ℝ)) +
      2 * max (betaArm n .ordArm) (betaArm n .tagArm) ≤
        (2 : ℝ) ^ (-(n : ℝ) / 20000)
  outside : ∀ α : ArmT,
    ((endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2)) *
      (∑ j ∈ offBandSources n α, (Cbin n j : ℝ)) ≤
        8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ))
  narrow : ∀ α : ArmT,
    ((endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2)) *
      (∑ j ∈ offNarrowSources n α, (Cbin n j : ℝ)) ≤
        8 * (n : ℝ) ^ (-(19 : ℝ))
  transfer :
    etaCost n ≤ Real.exp (-12 * Real.sqrt (n : ℝ)) ∧
    2 * etaCost n ≤ Real.exp (-8 * Real.sqrt (n : ℝ)) ∧
    etaCost n ≤ (n : ℝ) ^ (-(4 : ℝ))
  tail : TailCoeff n (endDim n) < (1 : ℚ) / 4
  height :
    let D0 : ℝ := 1 - (n : ℝ) ^ (-(12 : ℝ)) - 2 * (n : ℝ) ^ (-(11 : ℝ))
    D0 ≥ (1 : ℝ) / 2 + 6 * (n : ℝ) ^ (-(4 : ℝ)) ∧
    8 * (n : ℝ) ^ (-(19 : ℝ)) * (n : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) ^ (-(5 : ℝ)) ∧
    etaCost n + (n : ℝ) ^ (-(5 : ℝ)) ≤ 2 * (n : ℝ) ^ (-(4 : ℝ))

/-! ### Exact 1000th-power binomial/entropy bounds (no calculus required) -/

theorem central_choose_lower (n : ℕ) (hn : 2 ≤ n) :
    (2 : ℝ) ^ n / ((n : ℝ) + 1) ≤ (Cbin n (midR n) : ℝ) := by
  have hp0 : (0 : ℝ) < (1 : ℝ) / 2 := by norm_num
  have hp1 : (1 : ℝ) / 2 < 1 := by norm_num
  have hmode := (prob_mode_at_floor n hp0 hp1).2
  have hlow := choose_mul_prob_mode hp0 hp1 hmode
  have hfl : Nat.floor (((n : ℝ) + 1) * ((1 : ℝ) / 2)) = (n + 1) / 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · have : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
      have hcast : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
      linarith
    · have : n + 1 < 2 * ((n + 1) / 2) + 2 := by omega
      have hcast : (n : ℝ) + 1 < 2 * (((n + 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast this
      linarith
  rw [hfl] at hlow
  have hch_eq : Nat.choose n ((n + 1) / 2) = Cbin n (midR n) := by
    unfold Cbin midR
    by_cases hev : n % 2 = 0
    · have : (n + 1) / 2 = n / 2 := by omega
      rw [this]
    · have hsub : n - (n / 2) = (n + 1) / 2 := by omega
      rw [← hsub, Nat.choose_symm (by omega)]
  rw [hch_eq] at hlow
  have hpow : ((1 : ℝ) / 2) ^ ((n + 1) / 2) * (1 - (1 : ℝ) / 2) ^ (n - (n + 1) / 2) =
      ((1 : ℝ) / 2) ^ n := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add,
      Nat.add_sub_of_le (by omega : (n + 1) / 2 ≤ n)]
  rw [mul_assoc, hpow] at hlow
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlow (le_of_lt h2pos)
  have hcancel : (2 : ℝ) ^ n * ((1 : ℝ) / 2) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ n / ((n : ℝ) + 1)
      = (2 : ℝ) ^ n * (1 / ((n : ℝ) + 1)) := by ring
    _ ≤ (2 : ℝ) ^ n * ((Cbin n (midR n) : ℝ) * ((1 : ℝ) / 2) ^ n) := hmul
    _ = (Cbin n (midR n) : ℝ) * ((2 : ℝ) ^ n * ((1 : ℝ) / 2) ^ n) := by ring
    _ = (Cbin n (midR n) : ℝ) := by rw [hcancel, mul_one]

theorem choose_tCut_upper_pow1000 (n : ℕ) (hn : 100 ≤ n) :
    ((Cbin n (tCut n) : ℝ) ^ 1000) ≤ ((E_rat 1000 : ℝ) ^ n) := by
  set a := tCut n
  have ha_le : a ≤ n := by unfold a tCut; omega
  have hprob := choose_mul_prob_le_one n a ha_le (p := (39 : ℝ) / 100) (by norm_num) (by norm_num)
  have h1 : (Cbin n a : ℝ) ≤ ((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a) := by
    unfold Cbin
    have hpos : (0 : ℝ) < ((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - a) := by positivity
    have hprob' : (Nat.choose n a : ℝ) * (((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - a)) ≤ 1 := by
      rw [show (1 : ℝ) - 39 / 100 = 61 / 100 by norm_num] at hprob
      linarith
    have hmul := mul_le_mul_of_nonneg_right hprob'
      (show (0 : ℝ) ≤ ((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a) by positivity)
    have hcan : (((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - a)) *
        (((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a)) = 1 := by
      calc (((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - a)) *
            (((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a))
          = (((39 : ℝ) / 100) * ((100 : ℝ) / 39)) ^ a *
            (((61 : ℝ) / 100) * ((100 : ℝ) / 61)) ^ (n - a) := by rw [mul_pow, mul_pow]; ring
        _ = 1 := by norm_num
    calc (Nat.choose n a : ℝ)
        = ((Nat.choose n a : ℝ) * (((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - a))) *
            (((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a)) := by rw [mul_assoc, hcan, mul_one]
      _ ≤ 1 * (((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a)) := hmul
      _ = ((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a) := one_mul _
  -- Write `δ = 390 * n - 1000 * a ≥ 0`, so `a*1000 + δ = 390*n` and `(n-a)*1000 = 610*n + δ`
  have h1000a : a * 1000 ≤ 390 * n := by unfold a tCut; omega
  set δ := 390 * n - a * 1000
  have hna : (n - a) * 1000 = 610 * n + δ := by unfold δ a tCut; omega
  have h390 : a * 1000 + δ = 390 * n := Nat.add_sub_of_le h1000a
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 1000
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have hE_cast : (E_rat 1000 : ℝ) = ((100 : ℝ) / 39) ^ 390 * ((100 : ℝ) / 61) ^ 610 := by
    unfold E_rat
    have hsub1000 : 1000 - 390 = 610 := rfl
    rw [hsub1000]
    push_cast
    have h1000a : ((1000 : ℝ) / 390) = 100 / 39 := by norm_num
    have h1000b : ((1000 : ℝ) / 610) = 100 / 61 := by norm_num
    rw [← h1000a, ← h1000b, div_pow, div_pow, div_mul_div_comm, ← pow_add]
  refine le_trans hpow ?_
  rw [hE_cast, mul_pow, ← pow_mul, ← pow_mul, hna, pow_add]
  have h39_split : ((100 : ℝ) / 39) ^ (390 * n) = ((100 : ℝ) / 39) ^ (a * 1000) * ((100 : ℝ) / 39) ^ δ := by
    rw [← pow_add, h390]
  rw [h39_split]
  have hratio : ((100 : ℝ) / 61) ^ δ ≤ ((100 : ℝ) / 39) ^ δ :=
    pow_le_pow_left₀ (by positivity) (by norm_num) δ
  calc ((100 : ℝ) / 39) ^ (a * 1000) * (((100 : ℝ) / 61) ^ (610 * n) * ((100 : ℝ) / 61) ^ δ)
      = ((100 : ℝ) / 39) ^ (a * 1000) * ((100 : ℝ) / 61) ^ (610 * n) * ((100 : ℝ) / 61) ^ δ := by ring
    _ ≤ ((100 : ℝ) / 39) ^ (a * 1000) * ((100 : ℝ) / 61) ^ (610 * n) * ((100 : ℝ) / 39) ^ δ := by gcongr
    _ = ((100 : ℝ) / 39) ^ (a * 1000) * ((100 : ℝ) / 39) ^ δ * ((100 : ℝ) / 61) ^ (610 * n) := by ring

theorem choose_tCut_lower_pow1000 (n : ℕ) (hn : 100 ≤ n) :
    ((E_rat 1000 : ℝ) ^ n) ≤ ((8 * ((n : ℝ) + 1) * (Cbin n (tCut n) : ℝ)) ^ 1000) := by
  set a := tCut n
  have hp0 : (0 : ℝ) < (39 : ℝ) / 100 := by norm_num
  have hp1 : (39 : ℝ) / 100 < 1 := by norm_num
  have hmode := (prob_mode_at_floor n hp0 hp1).2
  have hlow_k := choose_mul_prob_mode hp0 hp1 hmode
  set k := Nat.floor (((n : ℝ) + 1) * ((39 : ℝ) / 100))
  have hk_cases : k = a ∨ k = a + 1 := by
    have hfl : k = (39 * (n + 1)) / 100 := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor
      · have : 100 * (39 * (n + 1) / 100) ≤ 39 * (n + 1) := by omega
        have hc : (100 : ℝ) * ((39 * (n + 1) / 100 : ℕ) : ℝ) ≤ 39 * ((n : ℝ) + 1) := by exact_mod_cast this
        linarith
      · have : 39 * (n + 1) < 100 * (39 * (n + 1) / 100) + 100 := by omega
        have hc : 39 * ((n : ℝ) + 1) < 100 * ((39 * (n + 1) / 100 : ℕ) : ℝ) + 100 := by exact_mod_cast this
        linarith
    unfold a tCut at *; omega
  have hTa_ge : 1 / (4 * ((n : ℝ) + 1)) ≤
      (Cbin n a : ℝ) * ((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - a) := by
    rw [show (1 : ℝ) - 39 / 100 = 61 / 100 by norm_num] at hlow_k
    rcases hk_cases with hka | hka
    · rw [hka] at hlow_k
      unfold Cbin
      have h1 : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact le_trans h1 hlow_k
    · rw [hka] at hlow_k
      have hstep := choose_step_ratio n a (by unfold a tCut; omega)
      have hsub : n - a = (n - (a + 1)) + 1 := by unfold a tCut; omega
      have hratio_ge : (1 : ℝ) / 4 * (((n - a : ℕ) : ℝ) * ((39 : ℝ) / 100)) ≤
          ((a + 1 : ℕ) : ℝ) * ((61 : ℝ) / 100) := by
        have hnat : 39 * (n - a) ≤ 4 * 61 * (a + 1) := by unfold a tCut; omega
        have hc : (39 : ℝ) * ((n - a : ℕ) : ℝ) ≤ 4 * 61 * ((a + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hcomp : (1 : ℝ) / 4 * ((Nat.choose n (a + 1) : ℝ) * ((39 : ℝ) / 100) ^ (a + 1) *
          ((61 : ℝ) / 100) ^ (n - (a + 1))) ≤
          (Cbin n a : ℝ) * ((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - a) := by
        unfold Cbin
        have hmul_pos : (0 : ℝ) < ((n - a : ℕ) : ℝ) := by
          have : 0 < n - a := by unfold a tCut; omega
          exact_mod_cast this
        have hLHS : ((n - a : ℕ) : ℝ) * ((1 : ℝ) / 4 * ((Nat.choose n (a + 1) : ℝ) * ((39 : ℝ) / 100) ^ (a + 1) *
            ((61 : ℝ) / 100) ^ (n - (a + 1)))) ≤
          ((n - a : ℕ) : ℝ) * ((Nat.choose n a : ℝ) * ((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - a)) := by
          have hpow61 : ((61 : ℝ) / 100) ^ (n - a) = ((61 : ℝ) / 100) ^ (n - (a + 1)) * ((61 : ℝ) / 100) := by
            rw [hsub, pow_succ]
          rw [pow_succ ((39 : ℝ) / 100), hpow61]
          calc ((n - a : ℕ) : ℝ) * ((1 : ℝ) / 4 * ((Nat.choose n (a + 1) : ℝ) * (((39 : ℝ) / 100) ^ a * ((39 : ℝ) / 100)) *
                ((61 : ℝ) / 100) ^ (n - (a + 1))))
              = (Nat.choose n (a + 1) : ℝ) * ((1 : ℝ) / 4 * (((n - a : ℕ) : ℝ) * ((39 : ℝ) / 100))) *
                  (((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - (a + 1))) := by ring
            _ ≤ (Nat.choose n (a + 1) : ℝ) * (((a + 1 : ℕ) : ℝ) * ((61 : ℝ) / 100)) *
                  (((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - (a + 1))) := by gcongr
            _ = ((Nat.choose n (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ)) * ((61 : ℝ) / 100) *
                  (((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - (a + 1))) := by ring
            _ = ((Nat.choose n a : ℝ) * ((n - a : ℕ) : ℝ)) * ((61 : ℝ) / 100) *
                  (((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - (a + 1))) := by rw [← hstep]
            _ = ((n - a : ℕ) : ℝ) * ((Nat.choose n a : ℝ) * ((39 : ℝ) / 100) ^ a *
                  (((61 : ℝ) / 100) ^ (n - (a + 1)) * ((61 : ℝ) / 100))) := by ring
        exact le_of_mul_le_mul_left hLHS hmul_pos
      calc 1 / (4 * ((n : ℝ) + 1))
          = (1 : ℝ) / 4 * (1 / ((n : ℝ) + 1)) := by field_simp
        _ ≤ (1 : ℝ) / 4 * ((Nat.choose n (a + 1) : ℝ) * ((39 : ℝ) / 100) ^ (a + 1) *
              ((61 : ℝ) / 100) ^ (n - (a + 1))) := by gcongr
        _ ≤ (Cbin n a : ℝ) * ((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - a) := hcomp
  have hinv : ((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a) ≤
      4 * ((n : ℝ) + 1) * (Cbin n a : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hTa_ge
      (show (0 : ℝ) ≤ (4 * ((n : ℝ) + 1)) * (((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a)) by positivity)
    have hcan : (((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - a)) *
        (((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a)) = 1 := by
      calc (((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - a)) *
            (((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a))
          = (((39 : ℝ) / 100) * ((100 : ℝ) / 39)) ^ a *
            (((61 : ℝ) / 100) * ((100 : ℝ) / 61)) ^ (n - a) := by rw [mul_pow, mul_pow]; ring
        _ = 1 := by norm_num
    have h4ne : (4 * ((n : ℝ) + 1)) ≠ 0 := by positivity
    calc ((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a)
        = (1 / (4 * ((n : ℝ) + 1))) * ((4 * ((n : ℝ) + 1)) *
            (((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a))) := by field_simp [h4ne]
      _ ≤ ((Cbin n a : ℝ) * ((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - a)) *
            ((4 * ((n : ℝ) + 1)) * (((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a))) := hmul
      _ = 4 * ((n : ℝ) + 1) * (Cbin n a : ℝ) *
            ((((39 : ℝ) / 100) ^ a * ((61 : ℝ) / 100) ^ (n - a)) *
              (((100 : ℝ) / 39) ^ a * ((100 : ℝ) / 61) ^ (n - a))) := by ring
      _ = 4 * ((n : ℝ) + 1) * (Cbin n a : ℝ) := by rw [hcan, mul_one]
  set δ := 390 * n - a * 1000
  have h1000a : a * 1000 ≤ 390 * n := by unfold a tCut; omega
  have hδ_lt : δ < 1000 := by unfold δ a tCut; omega
  have hna : (n - a) * 1000 = 610 * n + δ := by unfold δ a tCut; omega
  have h390 : a * 1000 + δ = 390 * n := Nat.add_sub_of_le h1000a
  have hpow := pow_le_pow_left₀ (by positivity) hinv 1000
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have hE_cast : (E_rat 1000 : ℝ) = ((100 : ℝ) / 39) ^ 390 * ((100 : ℝ) / 61) ^ 610 := by
    unfold E_rat
    have hsub1000 : 1000 - 390 = 610 := rfl
    rw [hsub1000]
    push_cast
    have h1000a : ((1000 : ℝ) / 390) = 100 / 39 := by norm_num
    have h1000b : ((1000 : ℝ) / 610) = 100 / 61 := by norm_num
    rw [← h1000a, ← h1000b, div_pow, div_pow, div_mul_div_comm, ← pow_add]
  rw [hE_cast, mul_pow, ← pow_mul, ← pow_mul]
  have h39_split : ((100 : ℝ) / 39) ^ (390 * n) = ((100 : ℝ) / 39) ^ (a * 1000) * ((100 : ℝ) / 39) ^ δ := by
    rw [← pow_add, h390]
  have hratio_le : ((100 : ℝ) / 39) ^ δ ≤ (2 : ℝ) ^ 1000 * ((100 : ℝ) / 61) ^ δ := by
    have hstep : ((100 : ℝ) / 39) ^ δ = ((61 : ℝ) / 39) ^ δ * ((100 : ℝ) / 61) ^ δ := by
      rw [← mul_pow]; norm_num
    rw [hstep]
    have h2δ : ((61 : ℝ) / 39) ^ δ ≤ (2 : ℝ) ^ 1000 := by
      calc ((61 : ℝ) / 39) ^ δ ≤ (2 : ℝ) ^ δ := pow_le_pow_left₀ (by positivity) (by norm_num) δ
        _ ≤ (2 : ℝ) ^ 1000 := pow_le_pow_right₀ (by norm_num) (le_of_lt hδ_lt)
    gcongr
  calc ((100 : ℝ) / 39) ^ (390 * n) * ((100 : ℝ) / 61) ^ (610 * n)
      = ((100 : ℝ) / 39) ^ (a * 1000) * ((100 : ℝ) / 61) ^ (610 * n) * ((100 : ℝ) / 39) ^ δ := by
          rw [h39_split, mul_right_comm]
    _ ≤ ((100 : ℝ) / 39) ^ (a * 1000) * ((100 : ℝ) / 61) ^ (610 * n) *
          ((2 : ℝ) ^ 1000 * ((100 : ℝ) / 61) ^ δ) := by gcongr
    _ = (2 : ℝ) ^ 1000 * (((100 : ℝ) / 39) ^ (a * 1000) * ((100 : ℝ) / 61) ^ ((n - a) * 1000)) := by
          rw [hna, pow_add]
          calc ((100 : ℝ) / 39) ^ (a * 1000) * ((100 : ℝ) / 61) ^ (610 * n) *
                ((2 : ℝ) ^ 1000 * ((100 : ℝ) / 61) ^ δ)
              = (2 : ℝ) ^ 1000 * (((100 : ℝ) / 39) ^ (a * 1000) * ((100 : ℝ) / 61) ^ (610 * n) *
                  ((100 : ℝ) / 61) ^ δ) := by
                rw [mul_left_comm _ ((2 : ℝ) ^ 1000), ← mul_assoc]
            _ = (2 : ℝ) ^ 1000 * (((100 : ℝ) / 39) ^ (a * 1000) *
                  (((100 : ℝ) / 61) ^ (610 * n) * ((100 : ℝ) / 61) ^ δ)) := by
                rw [mul_assoc (((100 : ℝ) / 39) ^ (a * 1000))]
    _ ≤ (2 : ℝ) ^ 1000 * ((4 * ((n : ℝ) + 1) * (Cbin n a : ℝ)) ^ 1000) := by gcongr
    _ = (8 * ((n : ℝ) + 1) * (Cbin n a : ℝ)) ^ 1000 := by rw [← mul_pow]; congr 1; ring

theorem widthBinM_upper_pow1000 (n : ℕ) (hn : 100 ≤ n) :
    ((widthBinM n : ℝ) ^ 1000) ≤ ((E_rat 952 : ℝ) ^ n) := by
  set a := tCut n
  set w := 562 * n / 1000
  have ha_le : a ≤ w + a - 1 := by unfold a w tCut; omega
  have hsub : w + a - 1 - a = w - 1 := by unfold a w tCut; omega
  have ha_bound : a * 1000 ≤ 390 * n := by
    have hdiv := Nat.div_mul_le_self (39 * n) 100
    calc a * 1000 = (39 * n / 100 * 100) * 10 := by unfold a tCut; ring
      _ ≤ (39 * n) * 10 := Nat.mul_le_mul_right 10 hdiv
      _ = 390 * n := by ring
  have hw_bound : (w - 1) * 1000 ≤ 562 * n :=
    le_trans (Nat.mul_le_mul_right 1000 (Nat.sub_le w 1)) (Nat.div_mul_le_self (562 * n) 1000)
  have hprob := choose_mul_prob_le_one (w + a - 1) a ha_le (p := (390 : ℝ) / 952)
    (by norm_num) (by norm_num)
  rw [hsub, show (1 : ℝ) - 390 / 952 = 562 / 952 by norm_num] at hprob
  have h1 : (widthBinM n : ℝ) ≤ ((952 : ℝ) / 390) ^ a * ((952 : ℝ) / 562) ^ (w - 1) := by
    unfold widthBinM
    have hmul := mul_le_mul_of_nonneg_right hprob
      (show (0 : ℝ) ≤ ((952 : ℝ) / 390) ^ a * ((952 : ℝ) / 562) ^ (w - 1) by positivity)
    have hcan : (((390 : ℝ) / 952) ^ a * ((562 : ℝ) / 952) ^ (w - 1)) *
        (((952 : ℝ) / 390) ^ a * ((952 : ℝ) / 562) ^ (w - 1)) = 1 := by
      calc (((390 : ℝ) / 952) ^ a * ((562 : ℝ) / 952) ^ (w - 1)) *
            (((952 : ℝ) / 390) ^ a * ((952 : ℝ) / 562) ^ (w - 1))
          = (((390 : ℝ) / 952) * ((952 : ℝ) / 390)) ^ a *
            (((562 : ℝ) / 952) * ((952 : ℝ) / 562)) ^ (w - 1) := by rw [mul_pow, mul_pow]; ring
        _ = 1 := by norm_num
    calc (Nat.choose (w + a - 1) a : ℝ)
        = ((Nat.choose (w + a - 1) a : ℝ) * ((390 : ℝ) / 952) ^ a * ((562 : ℝ) / 952) ^ (w - 1)) *
            (((952 : ℝ) / 390) ^ a * ((952 : ℝ) / 562) ^ (w - 1)) := by
              rw [mul_assoc (Nat.choose (w + a - 1) a : ℝ), mul_assoc, hcan, mul_one]
      _ ≤ 1 * (((952 : ℝ) / 390) ^ a * ((952 : ℝ) / 562) ^ (w - 1)) := hmul
      _ = ((952 : ℝ) / 390) ^ a * ((952 : ℝ) / 562) ^ (w - 1) := one_mul _
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 1000
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have hE_cast : (E_rat 952 : ℝ) = ((952 : ℝ) / 390) ^ 390 * ((952 : ℝ) / 562) ^ 562 := by
    unfold E_rat
    have hsub952 : 952 - 390 = 562 := rfl
    rw [hsub952]
    push_cast
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_add]
  rw [hE_cast, mul_pow, ← pow_mul, ← pow_mul]
  exact le_trans hpow (mul_le_mul
    (pow_le_pow_right₀ (by norm_num) ha_bound)
    (pow_le_pow_right₀ (by norm_num) hw_bound)
    (by positivity) (by positivity))

theorem tailBin_upper_pow1000 (n : ℕ) (hn : 100 ≤ n) :
    ((Nat.choose (Nat.pred (midR n + tCut n)) (tCut n) : ℝ) ^ 1000) ≤ ((E_rat 890 : ℝ) ^ n) := by
  set a := tCut n
  set r := midR n
  have ha_le : a ≤ Nat.pred (r + a) := by rw [Nat.pred_eq_sub_one]; unfold a r tCut midR; omega
  have hsub : Nat.pred (r + a) - a = r - 1 := by rw [Nat.pred_eq_sub_one]; unfold a r tCut midR; omega
  have ha_bound : a * 1000 ≤ 390 * n := by
    have hdiv := Nat.div_mul_le_self (39 * n) 100
    calc a * 1000 = (39 * n / 100 * 100) * 10 := by unfold a tCut; ring
      _ ≤ (39 * n) * 10 := Nat.mul_le_mul_right 10 hdiv
      _ = 390 * n := by ring
  have hr_bound : (r - 1) * 1000 ≤ 500 * n := by
    have hdiv := Nat.div_mul_le_self n 2
    calc (r - 1) * 1000 ≤ r * 1000 := Nat.mul_le_mul_right 1000 (Nat.sub_le r 1)
      _ = (n / 2 * 2) * 500 := by unfold r midR; ring
      _ ≤ n * 500 := Nat.mul_le_mul_right 500 hdiv
      _ = 500 * n := by ring
  have hprob := choose_mul_prob_le_one (Nat.pred (r + a)) a ha_le (p := (390 : ℝ) / 890)
    (by norm_num) (by norm_num)
  rw [hsub, show (1 : ℝ) - 390 / 890 = 500 / 890 by norm_num] at hprob
  have h1 : (Nat.choose (Nat.pred (r + a)) a : ℝ) ≤ ((890 : ℝ) / 390) ^ a * ((890 : ℝ) / 500) ^ (r - 1) := by
    have hmul := mul_le_mul_of_nonneg_right hprob
      (show (0 : ℝ) ≤ ((890 : ℝ) / 390) ^ a * ((890 : ℝ) / 500) ^ (r - 1) by positivity)
    have hcan : (((390 : ℝ) / 890) ^ a * ((500 : ℝ) / 890) ^ (r - 1)) *
        (((890 : ℝ) / 390) ^ a * ((890 : ℝ) / 500) ^ (r - 1)) = 1 := by
      calc (((390 : ℝ) / 890) ^ a * ((500 : ℝ) / 890) ^ (r - 1)) *
            (((890 : ℝ) / 390) ^ a * ((890 : ℝ) / 500) ^ (r - 1))
          = (((390 : ℝ) / 890) * ((890 : ℝ) / 390)) ^ a *
            (((500 : ℝ) / 890) * ((890 : ℝ) / 500)) ^ (r - 1) := by rw [mul_pow, mul_pow]; ring
        _ = 1 := by norm_num
    calc (Nat.choose (Nat.pred (r + a)) a : ℝ)
        = ((Nat.choose (Nat.pred (r + a)) a : ℝ) * ((390 : ℝ) / 890) ^ a * ((500 : ℝ) / 890) ^ (r - 1)) *
            (((890 : ℝ) / 390) ^ a * ((890 : ℝ) / 500) ^ (r - 1)) := by
              rw [mul_assoc (Nat.choose (Nat.pred (r + a)) a : ℝ), mul_assoc, hcan, mul_one]
      _ ≤ 1 * (((890 : ℝ) / 390) ^ a * ((890 : ℝ) / 500) ^ (r - 1)) := hmul
      _ = ((890 : ℝ) / 390) ^ a * ((890 : ℝ) / 500) ^ (r - 1) := one_mul _
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 1000
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have hE_cast : (E_rat 890 : ℝ) = ((890 : ℝ) / 390) ^ 390 * ((890 : ℝ) / 500) ^ 500 := by
    unfold E_rat
    have hsub890 : 890 - 390 = 500 := rfl
    rw [hsub890]
    push_cast
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_add]
  rw [hE_cast, mul_pow, ← pow_mul, ← pow_mul]
  exact le_trans hpow (mul_le_mul
    (pow_le_pow_right₀ (by norm_num) ha_bound)
    (pow_le_pow_right₀ (by norm_num) hr_bound)
    (by positivity) (by positivity))

theorem choose_mono_left_half (n j k : ℕ) (hjk : j ≤ k) (hk : 2 * k ≤ n) :
    Nat.choose n j ≤ Nat.choose n k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hjm ih =>
    have hm_le : Nat.choose n m ≤ Nat.choose n (m + 1) := by
      have h1 : Nat.choose n m * (n - m) = Nat.choose n (m + 1) * (m + 1) :=
        (Nat.choose_succ_right_eq n m).symm
      have h2 : m + 1 ≤ n - m := by omega
      have hmul : Nat.choose n m * (m + 1) ≤ Nat.choose n (m + 1) * (m + 1) := by
        rw [← h1]
        exact Nat.mul_le_mul_left _ h2
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    exact le_trans (ih (by omega)) hm_le

theorem mul_div_reassoc (A B C D : ℝ) : A * (B / C) * D = B * (A * D / C) := by ring

theorem pow1000_sq_split (x y : ℝ) :
    ((8 * x * y) ^ 1000) ^ 2 = (64 * x ^ 2) ^ 1000 * (y ^ 2) ^ 1000 := by
  rw [← mul_pow, ← pow_mul, mul_comm 1000 2, pow_mul]
  congr 1
  ring

theorem qrat_inv_cast (M : ℕ) :
    (2 : ℝ) ^ (1000 : ℕ) * (E_rat M : ℝ) / ((E_rat 1000 : ℝ) ^ 2) = ((Q_rat M : ℝ))⁻¹ := by
  unfold Q_rat
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, inv_div]

theorem qrat_952_gt : (2 : ℝ) ^ ((1 : ℝ) / 10) < (Q_rat 952 : ℝ) := by
  have hq : ((2 : ℝ) ^ (100 : ℕ)) < (Q_rat 952 : ℝ) ^ (1000 : ℕ) := by
    exact_mod_cast Q_rat_952_bounds.1
  have h1 : ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ (1000 : ℕ) = (2 : ℝ) ^ (100 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← h1] at hq
  by_contra hle
  push Not at hle
  have hQpos : (0 : ℝ) < (Q_rat 952 : ℝ) := by
    have : (0 : ℚ) < Q_rat 952 := by
      unfold Q_rat
      rw [E_rat_1000_eq, E_rat_952_eq]
      have := e100_pos; have := e952h_pos; positivity
    exact_mod_cast this
  exact not_lt_of_ge (pow_le_pow_left₀ (le_of_lt hQpos) hle 1000) hq

theorem qrat_890_gt : (2 : ℝ) ^ ((494 : ℝ) / 10) < (Q_rat 890 : ℝ) := by
  have hq : ((2 : ℝ) ^ (494 : ℕ)) < (Q_rat 890 : ℝ) ^ (10 : ℕ) := by
    exact_mod_cast Q_rat_890_bounds.1
  have h1 : ((2 : ℝ) ^ ((494 : ℝ) / 10)) ^ (10 : ℕ) = (2 : ℝ) ^ (494 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← h1] at hq
  by_contra hle
  push Not at hle
  have hQpos : (0 : ℝ) < (Q_rat 890 : ℝ) := by
    have : (0 : ℚ) < Q_rat 890 := by
      unfold Q_rat
      rw [E_rat_1000_eq, E_rat_890_eq]
      have := e100_pos; have := e89_pos; positivity
    exact_mod_cast this
  exact not_lt_of_ge (pow_le_pow_left₀ (le_of_lt hQpos) hle 10) hq

theorem mid_ratio_bound (n : ℕ) (hn : 10 ^ 12 ≤ n) :
    (2 : ℝ) ^ n * (widthBinM n : ℝ) / ((Cbin n (tCut n) : ℝ) ^ 2) ≤
      64 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(n : ℝ) / 10000) := by
  have hCa_pos : (0 : ℝ) < (Cbin n (tCut n) : ℝ) := by
    unfold Cbin tCut; exact_mod_cast Nat.choose_pos (by omega)
  have hM := widthBinM_upper_pow1000 n (by omega)
  have hC := choose_tCut_lower_pow1000 n (by omega)
  have hE1000_pos : (0 : ℝ) < (E_rat 1000 : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < E_rat 1000 by rw [E_rat_1000_eq]; exact pow_pos e100_pos 10)
  have hE952_pos : (0 : ℝ) < (E_rat 952 : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < E_rat 952 by rw [E_rat_952_eq]; exact pow_pos e952h_pos 2)
  have hQ_def := qrat_inv_cast 952
  have hpow1000 : ((2 : ℝ) ^ n * (widthBinM n : ℝ) / ((Cbin n (tCut n) : ℝ) ^ 2)) ^ 1000 ≤
      (64 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(n : ℝ) / 10000)) ^ 1000 := by
    have hden_ge : ((E_rat 1000 : ℝ) ^ 2) ^ n ≤
        (64 * ((n : ℝ) + 1) ^ 2) ^ 1000 * (((Cbin n (tCut n) : ℝ) ^ 2) ^ 1000) := by
      have hsq := pow_le_pow_left₀ (by positivity) hC 2
      calc ((E_rat 1000 : ℝ) ^ 2) ^ n
          = ((E_rat 1000 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((8 * ((n : ℝ) + 1) * (Cbin n (tCut n) : ℝ)) ^ 1000) ^ 2 := hsq
        _ = (64 * ((n : ℝ) + 1) ^ 2) ^ 1000 * (((Cbin n (tCut n) : ℝ) ^ 2) ^ 1000) :=
            pow1000_sq_split ((n : ℝ) + 1) (Cbin n (tCut n) : ℝ)
    have hfrac1 : ((2 : ℝ) ^ n * (widthBinM n : ℝ) / ((Cbin n (tCut n) : ℝ) ^ 2)) ^ 1000 ≤
        (64 * ((n : ℝ) + 1) ^ 2) ^ 1000 * (((Q_rat 952 : ℝ))⁻¹) ^ n := by
      rw [div_pow, mul_pow, ← pow_mul, mul_comm n 1000, pow_mul, ← hQ_def, div_pow,
        mul_pow ((2 : ℝ) ^ 1000)]
      rw [div_le_iff₀ (by positivity)]
      have hmul_M : ((2 : ℝ) ^ 1000) ^ n * (widthBinM n : ℝ) ^ 1000 ≤
          ((2 : ℝ) ^ 1000) ^ n * (E_rat 952 : ℝ) ^ n := by gcongr
      rw [mul_div_reassoc]
      have hge1 : 1 ≤ ((64 * ((n : ℝ) + 1) ^ 2) ^ 1000 * ((Cbin n (tCut n) : ℝ) ^ 2) ^ 1000) /
          ((E_rat 1000 : ℝ) ^ 2) ^ n := by
        rw [one_le_div (by positivity)]
        exact hden_ge
      calc ((2 : ℝ) ^ 1000) ^ n * (widthBinM n : ℝ) ^ 1000
          ≤ ((2 : ℝ) ^ 1000) ^ n * (E_rat 952 : ℝ) ^ n := hmul_M
        _ = ((2 : ℝ) ^ 1000) ^ n * (E_rat 952 : ℝ) ^ n * 1 := (mul_one _).symm
        _ ≤ (((2 : ℝ) ^ 1000) ^ n * (E_rat 952 : ℝ) ^ n) *
              (((64 * ((n : ℝ) + 1) ^ 2) ^ 1000 * ((Cbin n (tCut n) : ℝ) ^ 2) ^ 1000) /
                ((E_rat 1000 : ℝ) ^ 2) ^ n) :=
            mul_le_mul_of_nonneg_left hge1 (by positivity)
    refine le_trans hfrac1 ?_
    have hQinv : ((Q_rat 952 : ℝ)⁻¹) ^ n ≤ ((2 : ℝ) ^ (-(n : ℝ) / 10000)) ^ 1000 := by
      have hQ952_nn : (0 : ℝ) ≤ (Q_rat 952 : ℝ)⁻¹ :=
        inv_nonneg.mpr (le_of_lt (lt_trans (Real.rpow_pos_of_pos (by norm_num) _) qrat_952_gt))
      have h1 : (Q_rat 952 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-(1 : ℝ) / 10) := by
        rw [show -(1 : ℝ) / 10 = -((1 : ℝ) / 10) by ring, Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) (le_of_lt qrat_952_gt)
      calc ((Q_rat 952 : ℝ)⁻¹) ^ n
          ≤ ((2 : ℝ) ^ (-(1 : ℝ) / 10)) ^ n := pow_le_pow_left₀ hQ952_nn h1 n
        _ = ((2 : ℝ) ^ (-(n : ℝ) / 10000)) ^ (1000 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num)]
            congr 1; ring
    rw [mul_pow (64 * ((n : ℝ) + 1) ^ 2)]
    exact mul_le_mul_of_nonneg_left hQinv (by positivity)
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge hpow1000 (pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 1000 ≠ 0))

theorem tailCoeff_lt_quarter (n : ℕ) (hn : 10 ^ 12 ≤ n)
    (hpoly_le_2_20000 : 512 * ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ ((n : ℝ) / 20000)) :
    TailCoeff n (endDim n) < (1 : ℚ) / 4 := by
  suffices hR : ((TailCoeff n (endDim n) : ℚ) : ℝ) < (((1 : ℚ) / 4 : ℚ) : ℝ) by
    exact Rat.cast_lt.mp hR
  have h14 : (((1 : ℚ) / 4 : ℚ) : ℝ) = (1 : ℝ) / 4 := by norm_num
  rw [h14]
  have hCa_pos : (0 : ℝ) < (Cbin n (tCut n) : ℝ) := by
    unfold Cbin tCut; exact_mod_cast Nat.choose_pos (by omega)
  have hG_le : (G n : ℝ) ≤ (2 : ℝ) ^ n := by
    unfold G; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.pred_le n)
  have hcast : ((TailCoeff n (endDim n) : ℚ) : ℝ) =
      (((G n : ℝ) - (endDim n : ℝ)) * (Nat.choose (Nat.pred (midR n + tCut n)) (tCut n) : ℝ)) /
        ((Cbin n (tCut n) : ℝ) ^ 2) := by
    unfold TailCoeff midR tCut
    push_cast; rfl
  rw [hcast]
  have hle_2n : (((G n : ℝ) - (endDim n : ℝ)) * (Nat.choose (Nat.pred (midR n + tCut n)) (tCut n) : ℝ)) /
      ((Cbin n (tCut n) : ℝ) ^ 2) ≤
      (2 : ℝ) ^ n * (Nat.choose (Nat.pred (midR n + tCut n)) (tCut n) : ℝ) /
        ((Cbin n (tCut n) : ℝ) ^ 2) := by
    have hd_nn : (0 : ℝ) ≤ (endDim n : ℝ) := Nat.cast_nonneg _
    have hGd : (G n : ℝ) - (endDim n : ℝ) ≤ (2 : ℝ) ^ n := by linarith
    gcongr
  have hB := tailBin_upper_pow1000 n (by omega)
  have hC := choose_tCut_lower_pow1000 n (by omega)
  have hE1000_pos : (0 : ℝ) < (E_rat 1000 : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < E_rat 1000 by rw [E_rat_1000_eq]; exact pow_pos e100_pos 10)
  have hE890_pos : (0 : ℝ) < (E_rat 890 : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < E_rat 890 by rw [E_rat_890_eq]; exact pow_pos e89_pos 10)
  have hQ_def := qrat_inv_cast 890
  have hstep_tail :
      (2 : ℝ) ^ n * (Nat.choose (Nat.pred (midR n + tCut n)) (tCut n) : ℝ) /
        ((Cbin n (tCut n) : ℝ) ^ 2) ≤
      64 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-((494 : ℝ) / 10000) * (n : ℝ)) := by
    have hpow1000 :
        ((2 : ℝ) ^ n * (Nat.choose (Nat.pred (midR n + tCut n)) (tCut n) : ℝ) /
          ((Cbin n (tCut n) : ℝ) ^ 2)) ^ 1000 ≤
        (64 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-((494 : ℝ) / 10000) * (n : ℝ))) ^ 1000 := by
      have hden_ge : ((E_rat 1000 : ℝ) ^ 2) ^ n ≤
          (64 * ((n : ℝ) + 1) ^ 2) ^ 1000 * (((Cbin n (tCut n) : ℝ) ^ 2) ^ 1000) := by
        have hsq := pow_le_pow_left₀ (by positivity) hC 2
        calc ((E_rat 1000 : ℝ) ^ 2) ^ n
            = ((E_rat 1000 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ ((8 * ((n : ℝ) + 1) * (Cbin n (tCut n) : ℝ)) ^ 1000) ^ 2 := hsq
          _ = (64 * ((n : ℝ) + 1) ^ 2) ^ 1000 * (((Cbin n (tCut n) : ℝ) ^ 2) ^ 1000) :=
              pow1000_sq_split ((n : ℝ) + 1) (Cbin n (tCut n) : ℝ)
      have hfrac1 :
          ((2 : ℝ) ^ n * (Nat.choose (Nat.pred (midR n + tCut n)) (tCut n) : ℝ) /
            ((Cbin n (tCut n) : ℝ) ^ 2)) ^ 1000 ≤
          (64 * ((n : ℝ) + 1) ^ 2) ^ 1000 * (((Q_rat 890 : ℝ))⁻¹) ^ n := by
        rw [div_pow, mul_pow, ← pow_mul, mul_comm n 1000, pow_mul, ← hQ_def, div_pow,
          mul_pow ((2 : ℝ) ^ 1000)]
        rw [div_le_iff₀ (by positivity)]
        have hmul_B : ((2 : ℝ) ^ 1000) ^ n *
            (Nat.choose (Nat.pred (midR n + tCut n)) (tCut n) : ℝ) ^ 1000 ≤
            ((2 : ℝ) ^ 1000) ^ n * (E_rat 890 : ℝ) ^ n := by gcongr
        rw [mul_div_reassoc]
        have hge1 : 1 ≤ ((64 * ((n : ℝ) + 1) ^ 2) ^ 1000 * ((Cbin n (tCut n) : ℝ) ^ 2) ^ 1000) /
            ((E_rat 1000 : ℝ) ^ 2) ^ n := by
          rw [one_le_div (by positivity)]
          exact hden_ge
        calc ((2 : ℝ) ^ 1000) ^ n * (Nat.choose (Nat.pred (midR n + tCut n)) (tCut n) : ℝ) ^ 1000
            ≤ ((2 : ℝ) ^ 1000) ^ n * (E_rat 890 : ℝ) ^ n := hmul_B
          _ = ((2 : ℝ) ^ 1000) ^ n * (E_rat 890 : ℝ) ^ n * 1 := (mul_one _).symm
          _ ≤ (((2 : ℝ) ^ 1000) ^ n * (E_rat 890 : ℝ) ^ n) *
                (((64 * ((n : ℝ) + 1) ^ 2) ^ 1000 * ((Cbin n (tCut n) : ℝ) ^ 2) ^ 1000) /
                  ((E_rat 1000 : ℝ) ^ 2) ^ n) :=
              mul_le_mul_of_nonneg_left hge1 (by positivity)
      refine le_trans hfrac1 ?_
      have hQinv : ((Q_rat 890 : ℝ)⁻¹) ^ n ≤ ((2 : ℝ) ^ (-((494 : ℝ) / 10000) * (n : ℝ))) ^ 1000 := by
        have hQ890_nn : (0 : ℝ) ≤ (Q_rat 890 : ℝ)⁻¹ :=
          inv_nonneg.mpr (le_of_lt (lt_trans (Real.rpow_pos_of_pos (by norm_num) _) qrat_890_gt))
        have h1 : (Q_rat 890 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-((494 : ℝ) / 10)) := by
          rw [Real.rpow_neg (by norm_num)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) (le_of_lt qrat_890_gt)
        calc ((Q_rat 890 : ℝ)⁻¹) ^ n
            ≤ ((2 : ℝ) ^ (-((494 : ℝ) / 10))) ^ n := pow_le_pow_left₀ hQ890_nn h1 n
          _ = ((2 : ℝ) ^ (-((494 : ℝ) / 10000) * (n : ℝ))) ^ (1000 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num)]
              congr 1; ring
      rw [mul_pow (64 * ((n : ℝ) + 1) ^ 2)]
      exact mul_le_mul_of_nonneg_left hQinv (by positivity)
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hpow1000 (pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 1000 ≠ 0))
  have hlt4 : 64 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-((494 : ℝ) / 10000) * (n : ℝ)) < (1 : ℝ) / 4 := by
    have h1 : 64 * ((n : ℝ) + 1) ^ 2 ≤ (1 : ℝ) / 8 * (2 : ℝ) ^ ((n : ℝ) / 20000) := by
      linarith [hpoly_le_2_20000]
    have h2 : (2 : ℝ) ^ ((n : ℝ) / 20000) * (2 : ℝ) ^ (-((494 : ℝ) / 10000) * (n : ℝ)) ≤ 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp_le : (n : ℝ) / 20000 + -((494 : ℝ) / 10000) * (n : ℝ) ≤ 0 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    calc 64 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-((494 : ℝ) / 10000) * (n : ℝ))
        ≤ ((1 : ℝ) / 8 * (2 : ℝ) ^ ((n : ℝ) / 20000)) * (2 : ℝ) ^ (-((494 : ℝ) / 10000) * (n : ℝ)) := by gcongr
      _ = (1 : ℝ) / 8 * ((2 : ℝ) ^ ((n : ℝ) / 20000) * (2 : ℝ) ^ (-((494 : ℝ) / 10000) * (n : ℝ))) := by ring
      _ ≤ (1 : ℝ) / 8 * 1 := by gcongr
      _ < (1 : ℝ) / 4 := by norm_num
  exact lt_of_le_of_lt (le_trans hle_2n hstep_tail) hlt4

/-- Concrete constructor of `CrossEntropy n` for every `n ≥ 10 ^ 12`. -/
noncomputable def mkCrossEntropy (n : ℕ) (hn : 10 ^ 12 ≤ n) : CrossEntropy n := by
  let B := mkTBoardScale n hn
  let W := B.window
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnr : (1000 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := rpow_quarter_ge_thousand hn
  have hsqrt_ge : (10 ^ 6 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
    have : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hCa_pos : (0 : ℝ) < (Cbin n (tCut n) : ℝ) := by
    unfold Cbin tCut; exact_mod_cast Nat.choose_pos (by omega)
  have hCr_pos : (0 : ℝ) < (Cbin n (midR n) : ℝ) := by
    unfold Cbin midR; exact_mod_cast Nat.choose_pos (by omega)
  -- Helper: `512 * (n + 1)^2 ≤ 2 ^ (n / 20000)` for `n ≥ 10 ^ 12`
  have hpoly_le_2_20000 : 512 * ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ ((n : ℝ) / 20000) := by
    have hlog_lhs : Real.log (512 * ((n : ℝ) + 1) ^ 2) ≤ (n : ℝ) / 40000 := by
      have h1 : 512 * ((n : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 3 := by
        have h12 : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      push_cast at h2
      have h3 := log_le_four_rpow_quarter hn1
      have h4 : (n : ℝ) ^ ((1 : ℝ) / 4) * (10 ^ 9 : ℝ) ≤ (n : ℝ) := by
        have h34 : (10 ^ 9 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
          have hsq : (10 ^ 6 : ℝ) ≤ Real.sqrt (n : ℝ) := hsqrt_ge
          rw [← rpow_quarter_cube_eq_three_quarters (Nat.cast_nonneg n)]
          nlinarith
        have hm := rpow_quarter_mul_three_quarters (Nat.cast_nonneg n)
        nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) ((1 : ℝ) / 4)]
      linarith
    have hlog_rhs : (n : ℝ) / 40000 ≤ ((n : ℝ) / 20000) * Real.log 2 := by
      have := log_two_gt_half
      nlinarith
    have hle_exp := Real.exp_le_exp.mpr (le_trans hlog_lhs hlog_rhs)
    rw [Real.exp_log (by positivity)] at hle_exp
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
    exact hle_exp
  -- Helper: `C_a ≤ 2^(0.97 * n)`
  have hCa_le : (Cbin n (tCut n) : ℝ) ≤ (2 : ℝ) ^ ((97 : ℝ) / 100 * (n : ℝ)) := by
    have h1 := choose_tCut_upper_pow1000 n (by omega)
    have hE : (E_rat 1000 : ℝ) ≤ (2 : ℝ) ^ (970 : ℕ) := by
      exact_mod_cast le_of_lt E_rat_1000_lt_970
    have h2 : (Cbin n (tCut n) : ℝ) ^ 1000 ≤ ((2 : ℝ) ^ ((97 : ℝ) / 100 * (n : ℝ))) ^ 1000 := by
      calc (Cbin n (tCut n) : ℝ) ^ 1000
          ≤ (E_rat 1000 : ℝ) ^ n := h1
        _ ≤ ((2 : ℝ) ^ (970 : ℕ)) ^ n := pow_le_pow_left₀ (by exact_mod_cast le_of_lt (by rw [E_rat_1000_eq]; exact pow_pos e100_pos 10)) hE n
        _ = (2 : ℝ) ^ ((970 * n : ℕ) : ℝ) := by rw [← pow_mul, Real.rpow_natCast]
        _ = ((2 : ℝ) ^ ((97 : ℝ) / 100 * (n : ℝ))) ^ (1000 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; push_cast; ring
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) (by norm_num : 1000 ≠ 0)
    linarith
  -- Helper: `betaArm n α ≤ 2^(-n/50)`
  have hbeta_le : ∀ α : ArmT, betaArm n α ≤ (2 : ℝ) ^ (-(n : ℝ) / 50) := by
    intro α
    unfold betaArm
    have hsum_le : ∑ j ∈ earlySources n α, (Cbin n j : ℝ) ≤ 2 * (n : ℝ) * (Cbin n (tCut n) : ℝ) := by
      have hterm : ∀ j ∈ earlySources n α, (Cbin n j : ℝ) ≤ 2 * (Cbin n (tCut n) : ℝ) := by
        intro j hj
        have hlt : j < cutDeg n α := (Finset.mem_filter.mp hj).2
        have hcut_le : cutDeg n α ≤ tCut n + 1 := (alignUp_le _ _).2
        have hj_le : j ≤ tCut n + 1 := by omega
        by_cases hja : j ≤ tCut n
        · have hmono : Nat.choose n j ≤ Nat.choose n (tCut n) :=
            choose_mono_left_half n j (tCut n) hja (by unfold tCut; omega)
          have hc : (Cbin n j : ℝ) ≤ (Cbin n (tCut n) : ℝ) := by exact_mod_cast hmono
          linarith
        · have hjeq : j = tCut n + 1 := by omega
          rw [hjeq]
          have hst := choose_step_ratio n (tCut n) (by unfold tCut; omega)
          have h2le : ((n - tCut n : ℕ) : ℝ) ≤ 2 * ((tCut n + 1 : ℕ) : ℝ) := by
            have : n - tCut n ≤ 2 * (tCut n + 1) := by unfold tCut; omega
            exact_mod_cast this
          have hpos : (0 : ℝ) < ((tCut n + 1 : ℕ) : ℝ) := by positivity
          have hmul : (Cbin n (tCut n + 1) : ℝ) * ((tCut n + 1 : ℕ) : ℝ) ≤
              (2 * (Cbin n (tCut n) : ℝ)) * ((tCut n + 1 : ℕ) : ℝ) := by
            unfold Cbin
            rw [← hst]
            nlinarith
          exact le_of_mul_le_mul_right hmul hpos
      have hcard : (earlySources n α).card ≤ n := by
        have hsub : earlySources n α ⊆ Finset.range n := by
          intro j hj
          have h1 := (Finset.mem_filter.mp hj).1
          have h2 := (Finset.mem_filter.mp h1).1
          rw [Finset.mem_range] at h2 ⊢
          have := endDeg_add n (by omega)
          cases α <;> omega
        exact le_trans (Finset.card_le_card hsub) (by simp)
      calc ∑ j ∈ earlySources n α, (Cbin n j : ℝ)
          ≤ ∑ _j ∈ earlySources n α, (2 * (Cbin n (tCut n) : ℝ)) := Finset.sum_le_sum hterm
        _ = ((earlySources n α).card : ℝ) * (2 * (Cbin n (tCut n) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (2 * (Cbin n (tCut n) : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 2 * (n : ℝ) * (Cbin n (tCut n) : ℝ) := by ring
    have hprim : (endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2) ≤ 4 / (Cbin n (midR n) : ℝ) := by
      have hp := (B.primary α).2
      have hcp_pos : (0 : ℝ) < (Cbin n (lastSrc n α) : ℝ) ^ 2 := by
        have : 0 < Cbin n (lastSrc n α) := Nat.choose_pos (by have := (W.last α).2.2.2.1; omega)
        positivity
      rw [div_le_div_iff₀ hcp_pos hCr_pos, mul_comm (endDim n : ℝ)]
      exact_mod_cast hp
    have hCr_low := central_choose_lower n (by omega)
    have hstep1 : (endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2) *
        (∑ j ∈ earlySources n α, (Cbin n j : ℝ)) ≤
        8 * (n : ℝ) * ((n : ℝ) + 1) * (Cbin n (tCut n) : ℝ) / (2 : ℝ) ^ n := by
      have hdiv_cr : 1 / (Cbin n (midR n) : ℝ) ≤ ((n : ℝ) + 1) / (2 : ℝ) ^ n := by
        rw [div_le_div_iff₀ hCr_pos (by positivity)]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hCr_low
        linarith
      calc (endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2) * (∑ j ∈ earlySources n α, (Cbin n j : ℝ))
          ≤ (4 / (Cbin n (midR n) : ℝ)) * (2 * (n : ℝ) * (Cbin n (tCut n) : ℝ)) :=
            mul_le_mul hprim hsum_le (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)
        _ = 8 * (n : ℝ) * (Cbin n (tCut n) : ℝ) * (1 / (Cbin n (midR n) : ℝ)) := by ring
        _ ≤ 8 * (n : ℝ) * (Cbin n (tCut n) : ℝ) * (((n : ℝ) + 1) / (2 : ℝ) ^ n) := by gcongr
        _ = 8 * (n : ℝ) * ((n : ℝ) + 1) * (Cbin n (tCut n) : ℝ) / (2 : ℝ) ^ n := by ring
    refine le_trans hstep1 ?_
    have hpoly_small : 8 * (n : ℝ) * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ ((n : ℝ) / 100) := by
      have h1 : 8 * (n : ℝ) * ((n : ℝ) + 1) ≤ 512 * ((n : ℝ) + 1) ^ 2 := by nlinarith
      have h2 : (2 : ℝ) ^ ((n : ℝ) / 20000) ≤ (2 : ℝ) ^ ((n : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact le_trans h1 (le_trans hpoly_le_2_20000 h2)
    have hcomb : 8 * (n : ℝ) * ((n : ℝ) + 1) * (Cbin n (tCut n) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) / 100) * (2 : ℝ) ^ ((97 : ℝ) / 100 * (n : ℝ)) :=
      mul_le_mul hpoly_small hCa_le (Nat.cast_nonneg _) (by positivity)
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hcomb
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    refine le_trans hcomb ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have hG_le : (G n : ℝ) ≤ (2 : ℝ) ^ n := by
    unfold G
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.pred_le n)
  have hmid_ratio := mid_ratio_bound n hn
  have htail_lt := tailCoeff_lt_quarter n hn hpoly_le_2_20000
  -- Helper: `etaCost n ≤ exp(-12 √n)`
  have heta_12 : etaCost n ≤ Real.exp (-12 * Real.sqrt (n : ℝ)) := by
    unfold etaCost
    have h2_le_exp : (2 : ℝ) ^ (-(n : ℝ) / 50) ≤ Real.exp (-16 * Real.sqrt (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hl2 := log_two_gt_half
      have hns : 1600 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
        nlinarith
      nlinarith
    have hL_le : (L_n_cost n : ℝ) ≤ 9 * (n : ℝ) ^ 32 * Real.exp (3 * Real.sqrt (n : ℝ)) := by
      unfold L_n_cost
      push_cast
      have h9 : (9 : ℝ) ^ (Nat.sqrt n + 1) ≤ 9 * Real.exp (3 * Real.sqrt (n : ℝ)) := by
        rw [pow_succ, mul_comm _ (9 : ℝ)]
        gcongr
        have hs_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
          exact_mod_cast Nat.sqrt_le n
        calc (9 : ℝ) ^ (Nat.sqrt n)
            ≤ (Real.exp 3) ^ (Nat.sqrt n) := pow_le_pow_left₀ (by norm_num) (le_of_lt nine_lt_exp_three) _
          _ = Real.exp (3 * (Nat.sqrt n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (3 * Real.sqrt (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      calc (n : ℝ) ^ 32 * (9 : ℝ) ^ (Nat.sqrt n + 1)
          ≤ (n : ℝ) ^ 32 * (9 * Real.exp (3 * Real.sqrt (n : ℝ))) := by gcongr
        _ = 9 * (n : ℝ) ^ 32 * Real.exp (3 * Real.sqrt (n : ℝ)) := by ring
    have hpoly_exp : 81 * (n : ℝ) ^ 33 ≤ Real.exp (Real.sqrt (n : ℝ)) := by
      have h1 : 81 * (n : ℝ) ^ 33 ≤ (n : ℝ) ^ 34 := by
        have h12 : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have : (81 : ℝ) ≤ (n : ℝ) := by linarith
        calc 81 * (n : ℝ) ^ 33 ≤ (n : ℝ) * (n : ℝ) ^ 33 := by gcongr
          _ = (n : ℝ) ^ 34 := by rw [← pow_succ']
      have hlog : Real.log (81 * (n : ℝ) ^ 33) ≤ Real.sqrt (n : ℝ) := by
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2
        push_cast at h2
        have h3 := log_le_four_rpow_quarter hn1
        have h4 : 136 * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (n : ℝ) := by
          rw [← rpow_quarter_sq_eq_sqrt (Nat.cast_nonneg n)]
          nlinarith
        linarith
      have hexp := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (by positivity)] at hexp
    have h1_plus : (2 : ℝ) ^ (-(n : ℝ) / 50) + 8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ)) ≤
        9 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ)) := by
      have : (1 : ℝ) ≤ (n : ℝ) := hn1
      nlinarith [Real.exp_pos (-16 * Real.sqrt (n : ℝ))]
    calc ((2 : ℝ) ^ (-(n : ℝ) / 50) + 8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ))) * (L_n_cost n : ℝ)
        ≤ (9 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ))) *
            (9 * (n : ℝ) ^ 32 * Real.exp (3 * Real.sqrt (n : ℝ))) :=
          mul_le_mul h1_plus hL_le (Nat.cast_nonneg _) (by positivity)
      _ = (81 * (n : ℝ) ^ 33) * (Real.exp (-16 * Real.sqrt (n : ℝ)) * Real.exp (3 * Real.sqrt (n : ℝ))) := by ring
      _ ≤ Real.exp (Real.sqrt (n : ℝ)) * (Real.exp (-16 * Real.sqrt (n : ℝ)) * Real.exp (3 * Real.sqrt (n : ℝ))) := by gcongr
      _ = Real.exp (-12 * Real.sqrt (n : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1; ring
  have heta_n4 : etaCost n ≤ (n : ℝ) ^ (-(4 : ℝ)) := by
    refine le_trans heta_12 ?_
    have hlog : Real.log ((n : ℝ) ^ (4 : ℕ)) ≤ 12 * Real.sqrt (n : ℝ) := by
      rw [Real.log_pow]
      push_cast
      have h3 := log_le_four_rpow_quarter hn1
      have h4 : 16 * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ 12 * Real.sqrt (n : ℝ) := by
        rw [← rpow_quarter_sq_eq_sqrt (Nat.cast_nonneg n)]
        nlinarith
      linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by positivity)] at hexp
    rw [Real.rpow_neg (Nat.cast_nonneg n), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, show (-12 : ℝ) * Real.sqrt (n : ℝ) = -(12 * Real.sqrt (n : ℝ)) by ring,
      Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp
  refine
    { boards := B
      cut := by
        refine ⟨by unfold tCut; omega, by unfold tCut; omega, by omega, ?_⟩
        have hnat : (562 * n / 1000 + tCut n) < 4 * (n - tCut n) := by unfold tCut; omega
        have hpos : (0 : ℝ) < ((n - tCut n : ℕ) : ℝ) := by
          have : 0 < n - tCut n := by unfold tCut; omega
          exact_mod_cast this
        rw [div_lt_iff₀ hpos]
        exact_mod_cast hnat
      entropy := ⟨E_rat_1000_lt_980, Q_rat_952_bounds.1, Q_rat_952_bounds.2,
        Q_rat_890_bounds.1, Q_rat_890_bounds.2⟩
      rounding := fun m hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        have ha0 : 0 < tCut n := by unfold tCut; omega
        have ham : tCut n < m := by
          rcases hm with rfl | rfl | rfl
          · unfold tCut; omega
          · unfold tCut; omega
          · unfold tCut midR; omega
        exact ⟨ha0, ham, binomial_entropy_bounds m (tCut n) ha0 ham⟩
      early := hbeta_le
      middle := by
        have hGd : ((G n + endDim n : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
          have h1 : G n + endDim n ≤ 2 * G n := by have := W.mass.2.1; omega
          have hc : ((G n + endDim n : ℕ) : ℝ) ≤ 2 * (G n : ℝ) := by exact_mod_cast h1
          linarith [hG_le]
        have h8Ca : 8 * (Cbin n (tCut n) : ℝ) ≤ (2 : ℝ) ^ n := by
          have h1 : (8 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 100 * (n : ℝ)) := by
            have h3 : (3 : ℝ) ≤ (3 : ℝ) / 100 * (n : ℝ) := by
              have : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith
            calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
              _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 100 * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
          calc 8 * (Cbin n (tCut n) : ℝ)
              ≤ (2 : ℝ) ^ ((3 : ℝ) / 100 * (n : ℝ)) * (2 : ℝ) ^ ((97 : ℝ) / 100 * (n : ℝ)) :=
                mul_le_mul h1 hCa_le (Nat.cast_nonneg _) (by positivity)
            _ = (2 : ℝ) ^ n := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
                congr 1; ring
        have hsecond : 8 * (widthBinM n : ℝ) / (Cbin n (tCut n) : ℝ) ≤
            (2 : ℝ) ^ n * (widthBinM n : ℝ) / ((Cbin n (tCut n) : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ hCa_pos (by positivity)]
          calc 8 * (widthBinM n : ℝ) * (Cbin n (tCut n) : ℝ) ^ 2
              = (8 * (Cbin n (tCut n) : ℝ)) * ((widthBinM n : ℝ) * (Cbin n (tCut n) : ℝ)) := by ring
            _ ≤ (2 : ℝ) ^ n * ((widthBinM n : ℝ) * (Cbin n (tCut n) : ℝ)) := by gcongr
            _ = (2 : ℝ) ^ n * (widthBinM n : ℝ) * (Cbin n (tCut n) : ℝ) := by ring
        have hfirst : ((G n + endDim n : ℕ) : ℝ) * (widthBinM n : ℝ) / ((Cbin n (tCut n) : ℝ) ^ 2) ≤
            2 * ((2 : ℝ) ^ n * (widthBinM n : ℝ) / ((Cbin n (tCut n) : ℝ) ^ 2)) := by
          calc ((G n + endDim n : ℕ) : ℝ) * (widthBinM n : ℝ) / ((Cbin n (tCut n) : ℝ) ^ 2)
              ≤ (2 * (2 : ℝ) ^ n) * (widthBinM n : ℝ) / ((Cbin n (tCut n) : ℝ) ^ 2) := by gcongr
            _ = 2 * ((2 : ℝ) ^ n * (widthBinM n : ℝ) / ((Cbin n (tCut n) : ℝ) ^ 2)) := by ring
        have hsum12 :
            ((G n + endDim n : ℕ) : ℝ) * (widthBinM n : ℝ) / ((Cbin n (tCut n) : ℝ) ^ 2) +
              8 * (widthBinM n : ℝ) / (Cbin n (tCut n) : ℝ) ≤
              (1 : ℝ) / 2 * (2 : ℝ) ^ (-(n : ℝ) / 20000) := by
          have h3 : 3 * (64 * ((n : ℝ) + 1) ^ 2) ≤ (1 : ℝ) / 2 * (2 : ℝ) ^ ((n : ℝ) / 20000) := by
            nlinarith [hpoly_le_2_20000]
          calc ((G n + endDim n : ℕ) : ℝ) * (widthBinM n : ℝ) / ((Cbin n (tCut n) : ℝ) ^ 2) +
                8 * (widthBinM n : ℝ) / (Cbin n (tCut n) : ℝ)
              ≤ 3 * ((2 : ℝ) ^ n * (widthBinM n : ℝ) / ((Cbin n (tCut n) : ℝ) ^ 2)) := by linarith
            _ ≤ 3 * (64 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(n : ℝ) / 10000)) := by gcongr
            _ = (3 * (64 * ((n : ℝ) + 1) ^ 2)) * (2 : ℝ) ^ (-(n : ℝ) / 10000) := by ring
            _ ≤ ((1 : ℝ) / 2 * (2 : ℝ) ^ ((n : ℝ) / 20000)) * (2 : ℝ) ^ (-(n : ℝ) / 10000) := by gcongr
            _ = (1 : ℝ) / 2 * ((2 : ℝ) ^ ((n : ℝ) / 20000) * (2 : ℝ) ^ (-(n : ℝ) / 10000)) := by ring
            _ = (1 : ℝ) / 2 * (2 : ℝ) ^ (-(n : ℝ) / 20000) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 2; ring
        have hbeta_half : 2 * max (betaArm n .ordArm) (betaArm n .tagArm) ≤
            (1 : ℝ) / 2 * (2 : ℝ) ^ (-(n : ℝ) / 20000) := by
          have hmax : max (betaArm n .ordArm) (betaArm n .tagArm) ≤ (2 : ℝ) ^ (-(n : ℝ) / 50) :=
            max_le (hbeta_le .ordArm) (hbeta_le .tagArm)
          have h2exp : (4 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) / 50) ≤ (2 : ℝ) ^ (-(n : ℝ) / 20000) := by
            have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
            rw [h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          linarith
        linarith
      outside := fun α => by
        have hprim : (endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2) ≤ 4 / (Cbin n (midR n) : ℝ) := by
          have hp := (B.primary α).2
          have hcp_pos : (0 : ℝ) < (Cbin n (lastSrc n α) : ℝ) ^ 2 := by
            have : 0 < Cbin n (lastSrc n α) := Nat.choose_pos (by have := (W.last α).2.2.2.1; omega)
            positivity
          rw [div_le_div_iff₀ hcp_pos hCr_pos, mul_comm (endDim n : ℝ)]
          exact_mod_cast hp
        have hterm : ∀ j ∈ offBandSources n α,
            (Cbin n j : ℝ) / (Cbin n (midR n) : ℝ) ≤ Real.exp (-16 * Real.sqrt (n : ℝ)) := by
          intro j hj
          have h1 := Finset.mem_filter.mp hj
          have hmod_j : j % 2 = endDeg n α % 2 := (Finset.mem_filter.mp h1.1).2
          have hlt_s : j < headDeg n α := h1.2
          have hmod_s : headDeg n α % 2 = endDeg n α % 2 := alignUp_mod2 _ _
          have hj_le_s2 : j + 2 ≤ headDeg n α := by omega
          have hs_le : headDeg n α ≤ midR n - uRad n + 1 := (alignUp_le _ _).2
          have hu_le : uRad n ≤ midR n := W.radii.2.2
          set u_j := midR n - j
          have huj_ge : uRad n ≤ u_j := by omega
          have hj_eq : midR n - u_j = j := by omega
          have htail := binomial_tail_exp n u_j (by omega) (by unfold u_j midR; omega)
          rw [← midR, hj_eq] at htail
          refine le_trans htail ?_
          apply Real.exp_le_exp.mpr
          have hu_real : 4 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (u_j : ℝ) := by
            unfold uRad at huj_ge
            exact le_trans (Nat.le_ceil _) (by exact_mod_cast huj_ge)
          have hsq_u : 16 * (n : ℝ) * Real.sqrt (n : ℝ) ≤ (u_j : ℝ) ^ 2 := by
            have h16 : (4 * (n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = 16 * (n : ℝ) * Real.sqrt (n : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 4)),
                ← Real.rpow_mul (Nat.cast_nonneg n), Real.sqrt_eq_rpow,
                mul_assoc 16 (n : ℝ), ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
              norm_num
            rw [← h16]
            exact pow_le_pow_left₀ (by positivity) hu_real 2
          rw [div_le_iff₀ hn_pos]
          linarith
        have hcard : (offBandSources n α).card ≤ n := by
          have hsub : offBandSources n α ⊆ Finset.range n := by
            intro j hj
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
            rw [Finset.mem_range] at h1 ⊢
            have := endDeg_add n (by omega); cases α <;> omega
          exact le_trans (Finset.card_le_card hsub) (by simp)
        have hsum_div : (∑ j ∈ offBandSources n α, (Cbin n j : ℝ)) / (Cbin n (midR n) : ℝ) ≤
            (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ)) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          simp_rw [← div_eq_mul_inv]
          calc ∑ j ∈ offBandSources n α, (Cbin n j : ℝ) / (Cbin n (midR n) : ℝ)
              ≤ ∑ _j ∈ offBandSources n α, Real.exp (-16 * Real.sqrt (n : ℝ)) := Finset.sum_le_sum hterm
            _ = ((offBandSources n α).card : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        calc (endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2) *
              (∑ j ∈ offBandSources n α, (Cbin n j : ℝ))
            ≤ (4 / (Cbin n (midR n) : ℝ)) * (∑ j ∈ offBandSources n α, (Cbin n j : ℝ)) :=
              mul_le_mul_of_nonneg_right hprim (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
          _ = 4 * ((∑ j ∈ offBandSources n α, (Cbin n j : ℝ)) / (Cbin n (midR n) : ℝ)) := by ring
          _ ≤ 4 * ((n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ))) := by gcongr
          _ ≤ 8 * (n : ℝ) * Real.exp (-16 * Real.sqrt (n : ℝ)) := by
              nlinarith [Real.exp_pos (-16 * Real.sqrt (n : ℝ))]
      narrow := fun α => by
        have hprim : (endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2) ≤ 4 / (Cbin n (midR n) : ℝ) := by
          have hp := (B.primary α).2
          have hcp_pos : (0 : ℝ) < (Cbin n (lastSrc n α) : ℝ) ^ 2 := by
            have : 0 < Cbin n (lastSrc n α) := Nat.choose_pos (by have := (W.last α).2.2.2.1; omega)
            positivity
          rw [div_le_div_iff₀ hcp_pos hCr_pos, mul_comm (endDim n : ℝ)]
          exact_mod_cast hp
        have hterm : ∀ j ∈ offNarrowSources n α,
            (Cbin n j : ℝ) / (Cbin n (midR n) : ℝ) ≤ (n : ℝ) ^ (-(20 : ℝ)) := by
          intro j hj
          have h1 := Finset.mem_filter.mp hj
          have hmod_j : j % 2 = endDeg n α % 2 := (Finset.mem_filter.mp h1.1).2
          have hlt_s : j < narrowHeadDeg n α := h1.2
          have hmod_s : narrowHeadDeg n α % 2 = endDeg n α % 2 := alignUp_mod2 _ _
          have hj_le_s2 : j + 2 ≤ narrowHeadDeg n α := by omega
          have hs_le : narrowHeadDeg n α ≤ midR n - vRad n + 1 := (alignUp_le _ _).2
          have hv_le : vRad n ≤ midR n := le_trans W.radii.2.1 W.radii.2.2
          set u_j := midR n - j
          have huj_ge : vRad n ≤ u_j := by omega
          have hj_eq : midR n - u_j = j := by omega
          have htail := binomial_tail_exp n u_j (by omega) (by unfold u_j midR; omega)
          rw [← midR, hj_eq] at htail
          refine le_trans htail ?_
          have hv_real : Real.sqrt (20 * (n : ℝ) * Real.log (n : ℝ)) ≤ (u_j : ℝ) := by
            unfold vRad at huj_ge
            exact le_trans (Nat.le_ceil _) (by exact_mod_cast huj_ge)
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
          have hsq_v : 20 * (n : ℝ) * Real.log (n : ℝ) ≤ (u_j : ℝ) ^ 2 := by
            have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv_real 2
            rwa [Real.sq_sqrt (by positivity)] at this
          rw [Real.rpow_def_of_pos hn_pos]
          apply Real.exp_le_exp.mpr
          rw [div_le_iff₀ hn_pos]
          linarith
        have hcard : (offNarrowSources n α).card ≤ n := by
          have hsub : offNarrowSources n α ⊆ Finset.range n := by
            intro j hj
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
            rw [Finset.mem_range] at h1 ⊢
            have := endDeg_add n (by omega); cases α <;> omega
          exact le_trans (Finset.card_le_card hsub) (by simp)
        have hsum_div : (∑ j ∈ offNarrowSources n α, (Cbin n j : ℝ)) / (Cbin n (midR n) : ℝ) ≤
            (n : ℝ) ^ (-(19 : ℝ)) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          simp_rw [← div_eq_mul_inv]
          calc ∑ j ∈ offNarrowSources n α, (Cbin n j : ℝ) / (Cbin n (midR n) : ℝ)
              ≤ ∑ _j ∈ offNarrowSources n α, (n : ℝ) ^ (-(20 : ℝ)) := Finset.sum_le_sum hterm
            _ = ((offNarrowSources n α).card : ℝ) * (n : ℝ) ^ (-(20 : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℝ) * (n : ℝ) ^ (-(20 : ℝ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            _ = (n : ℝ) ^ (-(19 : ℝ)) := by
                rw [← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
                norm_num
        calc (endDim n : ℝ) / ((Cbin n (lastSrc n α) : ℝ) ^ 2) *
              (∑ j ∈ offNarrowSources n α, (Cbin n j : ℝ))
            ≤ (4 / (Cbin n (midR n) : ℝ)) * (∑ j ∈ offNarrowSources n α, (Cbin n j : ℝ)) :=
              mul_le_mul_of_nonneg_right hprim (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
          _ = 4 * ((∑ j ∈ offNarrowSources n α, (Cbin n j : ℝ)) / (Cbin n (midR n) : ℝ)) := by ring
          _ ≤ 4 * (n : ℝ) ^ (-(19 : ℝ)) := by gcongr
          _ ≤ 8 * (n : ℝ) ^ (-(19 : ℝ)) := by nlinarith [Real.rpow_pos_of_pos hn_pos (-(19 : ℝ))]
      transfer := by
        refine ⟨heta_12, ?_, heta_n4⟩
        have h2e : 2 * Real.exp (-12 * Real.sqrt (n : ℝ)) ≤ Real.exp (-8 * Real.sqrt (n : ℝ)) := by
          have hlog2 : (2 : ℝ) ≤ Real.exp (4 * Real.sqrt (n : ℝ)) := by
            have := Real.add_one_le_exp (4 * Real.sqrt (n : ℝ))
            linarith
          calc 2 * Real.exp (-12 * Real.sqrt (n : ℝ))
              ≤ Real.exp (4 * Real.sqrt (n : ℝ)) * Real.exp (-12 * Real.sqrt (n : ℝ)) := by gcongr
            _ = Real.exp (-8 * Real.sqrt (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        exact le_trans (mul_le_mul_of_nonneg_left heta_12 (by norm_num)) h2e
      tail := htail_lt
      height := by
        have h12 : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hn4_le : (n : ℝ) ^ (-(4 : ℝ)) ≤ 1 / 100 := by
          rw [Real.rpow_neg (Nat.cast_nonneg n), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [pow_pos hn_pos 3]
        have hn11_le : (n : ℝ) ^ (-(11 : ℝ)) ≤ (n : ℝ) ^ (-(4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        have hn12_le : (n : ℝ) ^ (-(12 : ℝ)) ≤ (n : ℝ) ^ (-(4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        have hn5_le : (n : ℝ) ^ (-(5 : ℝ)) ≤ (n : ℝ) ^ (-(4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        refine ⟨by linarith, ?_, by linarith⟩
        have hpow_eq : (n : ℝ) ^ (-(19 : ℝ)) * (n : ℝ) ^ (4 : ℕ) = (n : ℝ) ^ (-(15 : ℝ)) := by
          rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_add hn_pos]; norm_num
        rw [mul_assoc, hpow_eq]
        have h8_le : (8 : ℝ) ≤ (n : ℝ) ^ (10 : ℝ) := by
          have : (8 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
          exact le_trans this (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
        calc 8 * (n : ℝ) ^ (-(15 : ℝ))
            ≤ (n : ℝ) ^ (10 : ℝ) * (n : ℝ) ^ (-(15 : ℝ)) := by gcongr
          _ = (n : ℝ) ^ (-(5 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num }

theorem eventually_CrossEntropy : ∃ N ≥ 3, ∀ n ≥ N, Nonempty (CrossEntropy n) :=
  ⟨10 ^ 12, by norm_num, fun n hn => ⟨mkCrossEntropy n hn⟩⟩

/-! ### Contracts 12–14/25: `NumericT`, `eventuallyT`, `endpointsT` (all zero free universes) -/

/-- Contract 12/25: `NumericT` (zero free universes; `n3` is first conjunct, `TailCoeff n C_{ℓ₀} < 1/4`). -/
def NumericT (plan : UpstreamNumericPlan) (n : ℕ) : Prop :=
  3 ≤ n ∧
  Nonempty (LocalNumericData plan.c0 plan.C_big plan.remainder plan.N0 n) ∧
  ∃ _h : CrossEntropy n,
    Nonempty (TWindowBounds n) ∧
    Nonempty (TBoardScale n) ∧
    etaCost n ≤ Real.exp (-12 * Real.sqrt (n : ℝ)) ∧
    TailCoeff n (endDim n) < (1 : ℚ) / 4

/-- Contract 13/25: `eventuallyT` (zero free universes; combines `plan.N0` with `eventually_CrossEntropy`). -/
theorem eventuallyT (plan : UpstreamNumericPlan) :
    ∃ N ≥ 3, ∀ n ≥ N, NumericT plan n := by
  obtain ⟨Nce, hNce3, hce⟩ := eventually_CrossEntropy
  refine ⟨max plan.N0 Nce, le_trans plan.hN0 (le_max_left _ _), fun n hn => ?_⟩
  have hn_plan : plan.N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn_ce : Nce ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hCE⟩ := hce n hn_ce
  exact ⟨le_trans plan.hN0 hn_plan, ⟨plan.at_large n hn_plan⟩,
    ⟨hCE, ⟨hCE.boards.window⟩, ⟨hCE.boards⟩, hCE.transfer.1, hCE.tail⟩⟩

/-- Contract 14/25: `endpointsT` (zero free universes). -/
theorem endpointsT (plan : UpstreamNumericPlan) (n : ℕ) (num : NumericT plan n) :
    let r := midR n
    (endDeg n .ordArm, endDeg n .tagArm) =
      (if n % 4 = 0 then (r - 1, r + 1)
       else if n % 4 = 1 then (r, r + 1)
       else if n % 4 = 2 then (r, r)
       else (r + 1, r)) ∧
    endDeg n .ordArm + endDeg n .tagArm = n ∧
    Odd (endDeg n .tagArm) ∧
    endDim n = Cbin n (endDeg n .ordArm) ∧
    endDim n = Cbin n (endDeg n .tagArm) ∧
    (∑ α : ArmT, ∑ j ∈ armSources n α, Cbin n j) + endDim n = G n ∧
    ∀ α : ArmT,
      lastSrc n α + 2 = endDeg n α ∧
      2 ≤ headDeg n α ∧
      headDeg n α + 2 ≤ lastSrc n α := by
  rcases num with ⟨_, _, ⟨hCE, _, _, _, _⟩⟩
  let W := hCE.boards.window
  refine ⟨W.ends.1, W.ends.2.2.1, W.ends.2.1, W.ends.2.2.2.1, W.ends.2.2.2.2, W.mass.2.2,
    fun α => ⟨(W.last α).1, (W.heads α).1, (W.last α).2.2.1⟩⟩

end PermExit1P3C

end
