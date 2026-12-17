module
public import PermR107Core.DirectedRoots
public import PermR107Core.Paired

@[expose] public section
namespace PermR107Core

/-- The candidate radicand is an input so an inconsistent certificate is rejected.
The three script specializations use (b,c) = (2v,v), (4v,v/2), (3v,5v/8). -/
def tangent_cert (a b c rad : ℚ) : Option (ℚ × ℚ) :=
  if 0 < a ∧ 0 ≤ b ∧ 0 < rad ∧ rad = a ^ 2 + 2 * a * b - c then
    some (2 * (a + b + root_lo rad), 2 * (a + b + root_up rad))
  else none

theorem tangent_cert_sound {a b c rad lo hi : ℚ}
    (h : tangent_cert a b c rad = some (lo, hi)) :
    0 ≤ (b : ℝ) ∧ ∃ u : ℝ, a < u ∧ 0 < (lo : ℝ) ∧
    (lo : ℝ) ≤ 2 * (u + b) ∧ 2 * (u + b) ≤ (hi : ℝ) ∧
    (c : ℝ) = a * (2 * (u + b)) - u ^ 2 := by
  unfold tangent_cert at h
  split at h
  · rename_i hh
    obtain ⟨ha, hb, hr, hrad⟩ := hh
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨hl, hm, hu⟩ := root_enclosure hr.le
    have har : 0 < (a : ℝ) := by exact_mod_cast ha
    have hbr : 0 ≤ (b : ℝ) := by exact_mod_cast hb
    have hrr : 0 < (rad : ℝ) := by exact_mod_cast hr
    have he : (rad : ℝ) = (a : ℝ) ^ 2 + 2 * a * b - c := by exact_mod_cast hrad
    refine ⟨hbr, (a : ℝ) + Real.sqrt rad, lt_add_of_pos_right _ (Real.sqrt_pos.mpr hrr), ?_, ?_, ?_, ?_⟩
    · push_cast
      positivity
    · push_cast
      linarith
    · push_cast
      linarith
    · linarith only [Real.sq_sqrt hrr.le, he]
  · contradiction

theorem tangent_cert_bound {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    {a b c rad lo hi : ℚ} {κ v R : ℝ} (h : tangent_cert a b c rad = some (lo, hi))
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (h1 : ∑ i, p i * x i = 0) (h2 : ∑ i, p i * x i ^ 2 = v)
    (h3 : ∑ i, p i * x i ^ 3 ≤ κ * v) (h4 : ∑ i, p i * x i ^ 4 - v ^ 2 ≤ R) :
    ∑ i, p i * max (x i - a) 0 ^ 2 ≤
      (R + (v - c) ^ 2 + 4 * (b : ℝ) ^ 2 * v + 4 * (b : ℝ) * κ * v) / (lo : ℝ) ^ 2 := by
  obtain ⟨hb, u, _, hl, hd, _, hc⟩ := tangent_cert_sound h
  have e := tangent_bound p x hp hm h1 h2 h3 h4 hb (hl.trans_le hd) hc
  rw [le_div_iff₀ (pow_pos (hl.trans_le hd) 2)] at e
  rw [le_div_iff₀ (pow_pos hl 2)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hd 2)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _))).trans e

def jointRatio (lim delta ell : ℚ) :=
  if 0 < min ell delta then min 1 (lim * ell / delta) else 1

def jointRad (r lim delta ell cross : ℚ) :=
  delta ^ 2 + lim ^ 2 * ell ^ 2 +
    (r * delta ^ 2 + lim ^ 2 * ell ^ 2 / r + 2 * (1 + r) * lim * cross) / (2 + r)

def roundedCharge (gap r A E : ℚ) : ℚ :=
  let C := A + E
  let χ := A / C / (1 + 1 / (r * (2 + r)))
  if C = 0 then 0 else C ^ 2 / (2 * (gap + root_lo (gap ^ 2 + χ * C ^ 2)))

def joint_cost_cert (gap lim delta ell eps cross : ℚ) : Option ℚ :=
  let r := jointRatio lim delta ell
  let rad := jointRad r lim delta ell cross
  if 0 < r ∧ r ≤ 1 ∧ 0 < gap ∧ 0 ≤ lim ∧ 0 ≤ eps ∧ 0 ≤ rad then
    some (roundedCharge gap r (lim * root_up rad) (root_up (lim ^ 3) * eps))
  else none

theorem roundedCharge_sound {gap r A E : ℚ}
    (hb : 0 < gap) (hr : 0 < r) (ha : 0 ≤ A) (he : 0 ≤ E) :
    charge ((A : ℝ) + E) gap (A / ((A : ℝ) + E) / L22 r) ≤
      (roundedCharge gap r A E : ℝ) := by
  let C := A + E
  let t := A / C / (1 + 1 / (r * (2 + r)))
  have hc : 0 ≤ C := add_nonneg ha he
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrad : 0 ≤ gap ^ 2 + t * C ^ 2 := by positivity
  obtain ⟨hl, hm, _⟩ := root_enclosure hrad
  have ht' : (t : ℝ) = A / ((A : ℝ) + E) / L22 r := by
    unfold t C L22
    push_cast
    rfl
  have hc' : (C : ℝ) = (A : ℝ) + E := by unfold C; push_cast; rfl
  rw [← ht', ← hc']
  change _ ≤ (↑(if C = 0 then (0 : ℚ) else
    C ^ 2 / (2 * (gap + root_lo (gap ^ 2 + t * C ^ 2)))) : ℝ)
  split
  · rename_i hz
    simp [charge, hz]
  · have hb' : 0 < (gap : ℝ) := by exact_mod_cast hb
    unfold charge
    push_cast at hm ⊢
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)

theorem joint_cost_cert_sound {gap lim delta ell eps cross out : ℚ}
    (h : joint_cost_cert gap lim delta ell eps cross = some out) {y : ℝ}
    (hy : 0 ≤ y) (hd : 0 ≤ y - y ^ 2 / L22 (jointRatio lim delta ell)) :
    let r := jointRatio lim delta ell
    let rad := jointRad r lim delta ell cross
    (lim : ℝ) * Real.sqrt rad * Real.sqrt (y - y ^ 2 / L22 r) +
      Real.sqrt ((lim : ℝ) ^ 3) * eps * Real.sqrt y - gap * y ≤ (out : ℝ) := by
  intro r rad
  change (if 0 < r ∧ r ≤ 1 ∧ 0 < gap ∧ 0 ≤ lim ∧ 0 ≤ eps ∧ 0 ≤ rad then
    some (roundedCharge gap r (lim * root_up rad) (root_up (lim ^ 3) * eps))
    else none) = some out at h
  split at h
  · rename_i hgood
    obtain ⟨hr, _, hb, hl, he, hrad⟩ := hgood
    obtain rfl := Option.some.inj h
    have hu := (root_lo_nonneg rad).trans (root_le_up rad)
    have hv := (root_lo_nonneg (lim ^ 3)).trans (root_le_up _)
    have ha' := mul_nonneg hl hu
    have he' := mul_nonneg hv he
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    have hh : 0 < L22 r := lt_of_lt_of_le zero_lt_one (L22_ge_one hr')
    have hb' : 0 < (gap : ℝ) := by exact_mod_cast hb
    have hA : 0 ≤ ((lim * root_up rad : ℚ) : ℝ) := by exact_mod_cast ha'
    have hE : 0 ≤ ((root_up (lim ^ 3) * eps : ℚ) : ℝ) := by exact_mod_cast he'
    apply le_trans _ (roundedCharge_sound hb hr ha' he')
    apply le_trans _ (paired_cost hA hE hh hb' hy hd)
    have hl' : 0 ≤ (lim : ℝ) := by exact_mod_cast hl
    have he'' : 0 ≤ (eps : ℝ) := by exact_mod_cast he
    have h1 := (root_enclosure hrad).2.2
    have h2 := (root_enclosure (pow_nonneg hl 3)).2.2
    push_cast at h2 ⊢
    gcongr
  · contradiction

end PermR107Core
