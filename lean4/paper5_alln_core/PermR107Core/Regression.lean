module
public import PermR107Core.RationalChecks

@[expose] public section
namespace PermR107Core

/-- Each assertion in the two-point test, including the strict comparison in both
directions. The old denominator is given its most favorable rounding. -/
def C01 (v : ℚ) : Prop :=
  let a : ℚ := 17 / 117
  let bad := a ^ 2 + (4 * a + 1) * v
  let lo := a + root_lo bad
  let hi := a + root_up bad
  let kl := lo - v / lo
  let kr := hi - v / hi
  let lower := v * (lo - a) ^ 2 / (hi ^ 2 + v)
  let upper := v * (hi - a) ^ 2 / (lo ^ 2 + v)
  let wrong := v * (kr + 4 * v) ^ 2 / (4 * (lo + 2 * v) ^ 2)
  let good := a ^ 2 + 2 * a * (4 * v) - v / 2
  let D := 2 * (a + 4 * v + root_up good)
  0 < lo - a ∧ (lo - a) ^ 2 ≤ bad ∧ bad ≤ (hi - a) ^ 2 ∧ 0 < kl ∧
  wrong < lower ∧ tangent_cert a (2 * v) v bad = none ∧
  tangent_cert a (4 * v) (v / 2) good = some (2 * (a + 4 * v + root_lo good), D) ∧
  upper < (v * (kl + 8 * v) ^ 2 + (v - v / 2) ^ 2) / D ^ 2

set_option maxHeartbeats 800000 in
theorem anti_bug_001 : C01 (1 / 1000) := by
  have ho := root_grid (q := (17/117)^2 + (4 * (17/117) + 1) * (1/1000))
    (m := 15064208643622) (by norm_num) (by norm_num [rootScale]) (by norm_num [rootScale])
  have hn := root_grid (q := (17/117)^2 + 2 * (17/117) * (4 * (1/1000)) - (1/1000)/2)
    (m := 14756095278580) (by norm_num) (by norm_num [rootScale]) (by norm_num [rootScale])
  unfold C01
  dsimp only
  simp only [tangent_cert, ho.1, ho.2, hn.1, hn.2]
  norm_num [rootScale]

set_option maxHeartbeats 800000 in
theorem anti_bug_01 : C01 (1 / 100) := by
  have ho := root_grid (q := (17/117)^2 + (4 * (17/117) + 1) * (1/100))
    (m := 19215568541322) (by norm_num) (by norm_num [rootScale]) (by norm_num [rootScale])
  have hn := root_grid (q := (17/117)^2 + 2 * (17/117) * (4 * (1/100)) - (1/100)/2)
    (m := 16654060540478) (by norm_num) (by norm_num [rootScale]) (by norm_num [rootScale])
  unfold C01
  dsimp only
  simp only [tangent_cert, ho.1, ho.2, hn.1, hn.2]
  norm_num [rootScale]

set_option maxHeartbeats 800000 in
theorem anti_bug_05 : C01 (1 / 20) := by
  have ho := root_grid (q := (17/117)^2 + (4 * (17/117) + 1) * (1/20))
    (m := 31649908480829) (by norm_num) (by norm_num [rootScale]) (by norm_num [rootScale])
  have hn := root_grid (q := (17/117)^2 + 2 * (17/117) * (4 * (1/20)) - (1/20)/2)
    (m := 23287657620361) (by norm_num) (by norm_num [rootScale]) (by norm_num [rootScale])
  unfold C01
  dsimp only
  simp only [tangent_cert, ho.1, ho.2, hn.1, hn.2]
  norm_num [rootScale]

/-- Multiplication by the Jacobi matrix in the monic basis from the script. -/
def monic (v h d u : ℚ) (w : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (v * w.2.1, w.1 + h * w.2.1 + d / v * w.2.2,
    w.2.1 + (u - d * u / (v * (u^2 - h*u - v))) * w.2.2)

def isNode (v h d u x : ℚ) : Prop :=
  let w := (1, x/v, (x^2 - h*x - v)/d)
  monic v h d u w = (x * w.1, x * w.2.1, x * w.2.2)

def jacobi_test (a v h R x y u p q t opt : ℚ) : Prop :=
  let d := R - h ^ 2 * v
  let F := u ^ 2 - h * u - v
  let B := u ^ 2 - 2 * a * u + v
  let b := (u * B - h * v) / (2 * (v + a * u))
  let D := 2 * (u + b)
  let c := a * D - u ^ 2
  let K := 1 + u ^ 2 / v + F ^ 2 / d
  let m := fun i : ℕ => p * x ^ i + q * y ^ i + t * u ^ i
  let M := monic v h d u
  let e := ((1,0,0) : ℚ × ℚ × ℚ)
  let L := (2*u+a-h)*v + a*u^2
  let T := v^2 + R - 4*u*h*v + 6*u^2*v + u^4
  let Q := fun z => v + a^2 - 2*z*L + z^2*T
  0 < a ∧ a < u ∧ 0 < v ∧ 0 < F ∧ 0 < d ∧ 0 ≤ b ∧
  F * (B + a*h) = d * (1 + a*u/v) ∧ 2*b = d*u/(v*F)-h ∧ -c = d/F-v ∧
  x < y ∧ y < a ∧ x^2 + 2*b*x - c = 0 ∧ y^2 + 2*b*y - c = 0 ∧
  0 < p ∧ 0 < q ∧ 0 < t ∧ t*K = 1 ∧
  m 0 = 1 ∧ m 1 = 0 ∧ m 2 = v ∧ m 3 = h*v ∧ m 4 = v^2 + R ∧
  (M e).1 = 0 ∧ (M (M e)).1 = v ∧ (M (M (M e))).1 = h*v ∧
  (M (M (M (M e)))).1 = v^2 + R ∧
  isNode v h d u x ∧ isNode v h d u y ∧ isNode v h d u u ∧
  p * max 0 (x-a)^2 + q * max 0 (y-a)^2 + t * max 0 (u-a)^2 = opt ∧
  (u-a)^2 / K = opt ∧ (R + (v-c)^2 + 4*b*v*(b+h)) / D^2 = opt ∧
  0 < T ∧ min (1 / (2*u)) (max 0 (L/T)) = 1 / D ∧ Q (1/D) = opt ∧
  opt ≤ Q 0 ∧ opt ≤ Q (1 / (2*u))

set_option maxHeartbeats 1200000 in
theorem jacobi_6_625 :
    jacobi_test (4/25) (1/25) (1/5) (2/625) (-1/5) 0 (2/5) (1/3) (1/2) (1/6) (6/625) ∧
    (6/625 : ℚ) = 0.0096 := by
  norm_num [jacobi_test, isNode, monic, min_def, max_def]

set_option maxHeartbeats 1200000 in
theorem jacobi_73_64 :
    jacobi_test (73/64) 1 (7/8) (21/16) (-3/4) (3/4) 2 (20/33) (4/15) (7/55) (385/4096) ∧
    let B := fun x : ℚ => x^2 - 2*(73/64)*x + 1
    let eqn := fun x : ℚ => (x^2 - x - 1) * (B x + 73/64) - (21/16 - 1)*(1 + 73/64*x)
    2 * B 2 = 7/8 ∧ (7/8 : ℚ) < 1 ∧ (2^2 - 1) * B 2 = 21/16 ∧
    (1 : ℚ) < 21/16 ∧ eqn (9/5) < 0 ∧ 0 < eqn 2 ∧ 2 * B 2 < 1 ∧
    (2 * B 2 - 7/8) / (2*(1 + (73/64)*2)) = 0 := by
  norm_num [jacobi_test, isNode, monic, min_def, max_def]

theorem jacobi_wrong_price :
    let a : ℚ := 4/25
    let v : ℚ := 1/25
    let D := 2 * (a + root_lo (a^2 + (4*a+1)*v) + 2*v)
    (2/625 + 16*v^3 + 8*v^2*(1/5))/D^2 < 0.005774 ∧ (0.005774 : ℚ) < 6/625 := by
  have h := root_grid (q := (4/25)^2 + (4*(4/25)+1)*(1/25)) (m := 30199337741082)
    (by norm_num) (by norm_num [rootScale]) (by norm_num [rootScale])
  dsimp only
  rw [h.1]
  norm_num [rootScale]

end PermR107Core
