module
public import PermR107Core.Regression
public import PermR107Core.Rademacher
public import PermR107Core.JacobiTwo

@[expose] public section
namespace PermR107Core

/-- The radicand used by the checker is the real paired quadratic form
with the joint trace substituted in its cross term. -/
theorem jointRad_eq {r : ℚ} (hr : 0 < r) (l d e c : ℚ) :
    (jointRad r l d e c : ℝ) =
      L11 r * (d:ℝ) ^ 2 + 2 * L12 r * l * c + L22 r * (l:ℝ) ^ 2 * (e:ℝ) ^ 2 := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  unfold jointRad L11 L12 L22
  push_cast
  field_simp
  ring

/-- The exact tangency mismatch is 2v for every positive tail variance. -/
theorem mismatch_rejected (a v : ℚ) (hv : 0 < v) :
    tangent_cert a (2*v) v (a^2 + (4*a+1)*v) = none := by
  unfold tangent_cert
  split
  · rename_i h
    linarith only [h.2.2.2,hv]
  · rfl

noncomputable section
open Jacobi

/-- The failure is witnessed by a genuine two-atom law. The corrected
positive-part bound is (107-2) on that very same law. -/
def SignFailure (v : ℝ) : Prop :=
  let a : ℝ := 17/117
  let u := a + Real.sqrt (a^2 + (4*a+1)*v)
  let k := u - v/u
  let p := twoP u (-(v/u))
  let x := twoX u (-(v/u))
  ExactLaw v k (k^2*v) p x ∧
  v * (k+4*v)^2 / (4 * (u+2*v)^2) < value a p x ∧
  value a p x ≤ (k^2*v + v^2/4 + 64*v^3 + 16*k*v^2) / (4 * D4 a v ^ 2)

theorem wrong_two_point {a v lo hi u : ℝ}
    (ha : 1/16 ≤ a) (hv : 0 < v) (hlo : a < lo) (hl : lo ≤ u) (hu : u ≤ hi)
    (hk : 0 < lo - v/lo)
    (hw : v * (hi - v/hi + 4*v)^2 / (4 * (lo+2*v)^2) <
      v * (lo-a)^2 / (hi^2 + v)) :
    let k := u - v/u
    let p := twoP u (-(v/u))
    let x := twoX u (-(v/u))
    ExactLaw v k (k^2*v) p x ∧
    v * (k+4*v)^2 / (4 * (u+2*v)^2) < value a p x ∧
    value a p x ≤ (k^2*v + v^2/4 + 64*v^3 + 16*k*v^2) / (4 * D4 a v ^ 2) := by
  intro k p x
  have ha' : 0 < a := by linarith
  have hl' := ha'.trans hlo
  have hu' := hl'.trans_le hl
  have hhi := hu'.trans_le hu
  have hn : -(v/u) < 0 := neg_neg_of_pos (by positivity)
  have H : ExactLaw v k (k^2*v) p x := two_exact hu' hn (by unfold k; ring)
    (by field_simp) (by unfold delta; ring)
  refine ⟨H, ?_, safe_quadratic_four p x (fun i => (H.pos i).le) H.mass H.mean H.second
    H.third.le H.fourth.le ha hv.le⟩
  have hk' : 0 < k := hk.trans_le (sub_le_sub hl (div_le_div_of_nonneg_left hv.le hl' hl))
  have hkh : k ≤ hi - v/hi := sub_le_sub hu (div_le_div_of_nonneg_left hv.le hu' hu)
  have he : value a p x = v * (u-a)^2 / (u^2 + v) := by
    unfold value
    rw [Fin.sum_univ_two]
    change u/(u - -(v/u)) * max (-(v/u)-a) 0 ^ 2 +
      -(-(v/u))/(u - -(v/u)) * max (u-a) 0 ^ 2 = _
    rw [max_eq_right (by linarith : -(v/u)-a ≤ 0), max_eq_left (by linarith : 0 ≤ u-a)]
    have hp : -(-(v/u))/(u - -(v/u)) = v/(u^2 + v) := by
      rw [div_eq_div_iff (sub_pos.mpr (hn.trans hu')).ne' (by positivity)]
      field_simp
      ring
    rw [hp]
    ring
  rw [he]
  apply lt_of_le_of_lt _ (hw.trans_le ?_)
  · gcongr
  · have hla : 0 ≤ lo-a := by linarith
    gcongr

theorem C01.sign_failure {v : ℚ} (h : C01 v) (hv : 0 < v) : SignFailure v := by
  let a : ℚ := 17/117
  let q := a^2 + (4*a+1)*v
  let lo := a + root_lo q
  let hi := a + root_up q
  have hq : 0 ≤ q := by dsimp [q,a]; positivity
  have hlo : 0 < lo - a := h.1
  have hk : 0 < lo - v/lo := h.2.2.2.1
  have hw : v * (hi - v/hi + 4*v)^2 / (4 * (lo+2*v)^2) <
      v * (lo-a)^2 / (hi^2 + v) := h.2.2.2.2.1
  obtain ⟨_,hl,hu⟩ := root_enclosure hq
  have e := wrong_two_point (a := (a:ℝ)) (v := (v:ℝ)) (lo := (lo:ℝ)) (hi := (hi:ℝ))
    (u := (a:ℝ) + Real.sqrt q) (by norm_num [a]) (by exact_mod_cast hv)
    (by exact_mod_cast sub_pos.mp hlo) (by unfold lo; push_cast; linarith)
    (by unfold hi; push_cast; linarith) (by exact_mod_cast hk) (by exact_mod_cast hw)
  unfold q a at e
  push_cast at e
  exact e

theorem anti_bug :
    SignFailure (1/1000) ∧ SignFailure (1/100) ∧ SignFailure (1/20) := by
  constructor
  · simpa using anti_bug_001.sign_failure (by norm_num)
  constructor
  · simpa using anti_bug_01.sign_failure (by norm_num)
  · simpa using anti_bug_05.sign_failure (by norm_num)

end
end PermR107Core
