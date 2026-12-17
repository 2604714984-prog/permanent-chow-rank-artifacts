module

public import PermExit1P3.Entropy
public import PermExit1P3.Sizes

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real

def slope (u : ℕ) := log (entropyNum u) - log (entropyDen u)

theorem slopeEq {u : ℕ} (hu : 390 < u) :
    slope u = -(390*log (390/(u:ℝ)) + ((u:ℝ)-390)*log (1-390/(u:ℝ))) := by
  have h : (390:ℝ) < u := by exact_mod_cast hu
  have p : 0 < (u:ℝ) := by linarith
  have d : 0 < (u:ℝ)-390 := by linarith
  unfold slope entropyNum entropyDen
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hu.le,Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    Nat.cast_sub hu.le, Nat.cast_ofNat, log_div (by norm_num) p.ne',
    show 1-390/(u:ℝ) = ((u:ℝ)-390)/u by field_simp,log_div d.ne' p.ne']
  ring

theorem slopeUpper : slope 1000 < 970*log 2 := by
  have f (x y : ℕ) (h : x < 2^970*y) (hx : 0 < x) (hy : 0 < y) :
      log x - log y < 970 * log 2 := by
    have a : (x:ℝ) < 2^970*(y:ℝ) := by exact_mod_cast h
    have b := log_lt_log (by positivity) a
    rw [log_mul (by positivity) (by positivity),log_pow] at b
    norm_num at b
    linarith
  exact f _ _ (by decide +kernel : entropyNum 1000 < 2^970 * entropyDen 1000) (by unfold entropyNum; positivity)
    (by decide +kernel)

theorem slopeGap : log 2 / 10 < 2*slope 1000-1000*log 2-slope 952 := by
  have f (x y z t : ℕ) (h : 2*(y^2*2^1000*z)^10 < (x^2*t)^10)
      (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t) :
      log 2 / 10 < 2*(log x-log y)-1000*log 2-(log z-log t) := by
    have a : (2:ℝ)*(y^2*2^1000*(z:ℝ))^10 < ((x:ℝ)^2*t)^10 := by exact_mod_cast h
    have b := log_lt_log (by positivity) a
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow] at b
    push_cast at b
    linarith
  exact f (entropyNum 1000) (entropyDen 1000) (entropyNum 952) (entropyDen 952)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem blockLog (u k : ℕ) (hu : 390 < u) :
    (k:ℝ)*slope u-log ((u:ℝ)*k+1) ≤ log (layer (u*k) (390*k)) ∧
    log (layer (u*k) (390*k)) ≤ (k:ℝ)*slope u := by
  have h : (390:ℝ) < u := by exact_mod_cast hu
  have p : 0 < (u:ℝ) := by linarith
  let x := 390/(u:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hy : x < 1 := (div_lt_one p).mpr h
  have hq : 0 < 1-x := sub_pos.mpr hy
  have a : 390*k ≤ u*k := Nat.mul_le_mul_right k hu.le
  have e : ((u*k:ℕ):ℝ)*x=((390*k:ℕ):ℝ) := by unfold x; push_cast; field_simp
  have b := massBounds hx hy e a
  have c := Nat.choose_pos a
  have hpos : 0 < pointMass (u*k) x (390*k) := by unfold pointMass; positivity
  have l := log_le_log (by norm_num) b.1
  have r := log_le_log hpos b.2
  rw [log_one,log_mul (by positivity) hpos.ne'] at l
  rw [log_one] at r
  have t : log (pointMass (u*k) x (390*k)) =
      log (layer (u*k) (390*k)) - k*slope u := by
    unfold pointMass layer
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,Nat.cast_sub a,slopeEq hu]
    push_cast
    unfold x
    ring
  rw [t] at l r
  rw [Nat.cast_mul] at l
  constructor <;> linarith


end PermExit1P3
