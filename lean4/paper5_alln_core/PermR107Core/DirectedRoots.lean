module
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Rat.Floor
public import PermR107Core.Truncation

@[expose] public section
namespace PermR107Core

/-- Rational grid of the reference checker. -/
def rootScale : ℚ := 10 ^ 14
def rootIndex (q : ℚ) := Nat.sqrt ⌊q * rootScale ^ 2⌋₊
def root_lo (q : ℚ) : ℚ := (rootIndex q : ℚ) / rootScale
def root_up (q : ℚ) : ℚ :=
  if (root_lo q) ^ 2 < q then (↑(rootIndex q) + 1) / rootScale else root_lo q

theorem scale_pos : 0 < rootScale := by norm_num [rootScale]

theorem root_lo_nonneg (q : ℚ) : 0 ≤ root_lo q :=
  div_nonneg (Nat.cast_nonneg _) scale_pos.le

theorem root_le_up (q : ℚ) : root_lo q ≤ root_up q := by
  unfold root_up
  split
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) scale_pos.le
  · exact le_rfl

theorem root_lo_sound {q : ℚ} (hq : 0 ≤ q) : root_lo q ^ 2 ≤ q := by
  rw [root_lo, div_pow, div_le_iff₀ (pow_pos scale_pos 2)]
  have hs : rootIndex q ^ 2 ≤ ⌊q * rootScale ^ 2⌋₊ := Nat.sqrt_le' _
  exact (show (rootIndex q : ℚ) ^ 2 ≤ ↑⌊q * rootScale ^ 2⌋₊ by exact_mod_cast hs).trans
    (Nat.floor_le (mul_nonneg hq (sq_nonneg _)))

theorem root_up_sound {q : ℚ} (hq : 0 ≤ q) : q ≤ root_up q ^ 2 := by
  unfold root_up
  split
  · rw [div_pow, le_div_iff₀ (pow_pos scale_pos 2)]
    have hs : ⌊q * rootScale ^ 2⌋₊ < (rootIndex q + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have he := (Nat.floor_lt (mul_nonneg hq (sq_nonneg (rootScale)))).mp hs
    exact le_of_lt (by push_cast at he; exact he)
  · exact le_of_not_gt (by assumption)

theorem root_enclosure {q : ℚ} (hq : 0 ≤ q) :
    0 ≤ (root_lo q : ℝ) ∧ (root_lo q : ℝ) ≤ Real.sqrt q ∧ Real.sqrt q ≤ (root_up q : ℝ) := by
  refine ⟨by exact_mod_cast root_lo_nonneg q, Real.le_sqrt_of_sq_le ?_, ?_⟩
  · exact_mod_cast root_lo_sound hq
  · exact Real.sqrt_le_iff.mpr ⟨by exact_mod_cast (root_lo_nonneg q).trans (root_le_up q),
      by exact_mod_cast root_up_sound hq⟩

/-- Certify the returned grid points by two small rational comparisons. -/
theorem root_grid {q : ℚ} {m : ℕ} (hq : 0 ≤ q)
    (hl : (m : ℚ) ^ 2 < q * rootScale ^ 2)
    (hu : q * rootScale ^ 2 < ((m : ℚ) + 1) ^ 2) :
    root_lo q = m / rootScale ∧ root_up q = (m + 1 : ℚ) / rootScale := by
  have h : m = rootIndex q := by
    apply Nat.eq_sqrt'.mpr
    constructor
    · exact Nat.le_floor (by push_cast; exact hl.le)
    · exact (Nat.floor_lt (mul_nonneg hq (sq_nonneg _))).mpr (by push_cast; exact hu)
  have e : root_lo q = m / rootScale := by rw [root_lo, h]
  refine ⟨e, ?_⟩
  have hlt : root_lo q ^ 2 < q := by
    rw [e, div_pow, div_lt_iff₀ (pow_pos scale_pos 2)]
    exact hl
  rw [root_up, ite_eq_left hlt, h]

end PermR107Core
