module

public import PermExit1P2.QuadRoom

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter
variable {n b : ℕ} {c : ℝ}

def prefixRoom (n b : ℕ) (c : ℝ) :=
  10000*((b:ℝ)+1)*(8*power n 3 4+24+10*power n 19 20+2*b) ≤ c*n

theorem prefixEventually (b : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, prefixRoom n b c := by
  have g := sublinearRoom (C:=10000*((b:ℝ)+1)*(42+2*b)) (by norm_num : (0:ℝ)<19/20)
    (by norm_num) hc
  filter_upwards [g,eventually_ge_atTop 1] with n h hn
  have u : (1:ℝ) ≤ n := by exact_mod_cast hn
  have y : 1 ≤ power n 19 20 := Real.one_le_rpow u (by norm_num)
  have v : power n 3 4 ≤ power n 19 20 := Real.rpow_le_rpow_of_exponent_le u (by norm_num)
  unfold prefixRoom
  rw [mul_assoc (10000*((b:ℝ)+1))] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ (42+2*b)*power n 19 20
  linarith [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) b)]

theorem prefixSmall (w : prefixRoom n b c) :
    10000*(8*power n 3 4+24+10*power n 19 20+2*b) ≤ c*n := by
  have p : 0 ≤ power n 3 4 := by unfold power;positivity
  have q : 0 ≤ power n 19 20 := by unfold power;positivity
  exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (by norm_num : (0:ℝ) ≤ 10000) (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) b)))
    (by positivity)) w

theorem halfLarge (w : prefixRoom n b c) (_hc : 0 < c) :
    1 < halfSample n c ∧ prefixLimit n + halfSample n c ≤ ⌊c*n⌋₊ ∧
    c*n/4 ≤ (halfSample n c:ℝ)-1 := by
  let r := ⌊c*n⌋₊
  let M := halfSample n c
  have a : (2:ℝ)*M ≤ r := by
    exact_mod_cast (show 2*M ≤ r by unfold M halfSample r;omega)
  have d : (r:ℝ) ≤ 2*M+1 := by
    exact_mod_cast (show r ≤ 2*M+1 by unfold M halfSample r;omega)
  have h := prefixSmall w
  have p : 0 ≤ power n 3 4 := by unfold power;positivity
  have q : 0 ≤ power n 19 20 := by unfold power;positivity
  have y : (prefixLimit n:ℝ) ≤ 3*power n 19 20 := Nat.floor_le (by positivity)
  have g : c*n < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have t := Nat.cast_nonneg (α:=ℝ) b
  exact ⟨by exact_mod_cast (show (1:ℝ) < M by linarith),
    by exact_mod_cast (show (prefixLimit n:ℝ)+M ≤ r by linarith),
    show _ ≤ (M:ℝ)-1 by linarith⟩

theorem prefixRepin (w : prefixRoom n b c) (hc : 0 < c) (hu : c ≤ 1) (hn : 0 < n)
    (m : ℕ) (hm : m ≤ n) :
    let M : ℝ := halfSample n c
    max (1/M) (m/(M*(M-1))) ≤ 32/(c^2*n) := by
  let M : ℝ := halfSample n c
  have g : c*n/4 ≤ M-1 := (halfLarge w hc).2.2
  have h : 0 < c*n/4 := by positivity
  have p : 0 < M-1 := h.trans_le g
  have q : 0 < M := by linarith
  have a := mul_le_mul_of_nonneg_right hu (show 0 ≤ c*n by positivity)
  have d := mul_le_mul (show c*n/4 ≤ M by linarith) g h.le q.le
  have e := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ n by exact_mod_cast hm)
    (by positivity : 0 ≤ c^2*n)
  exact max_le ((div_le_div_iff₀ q (by positivity)).mpr (by linarith))
    ((div_le_div_iff₀ (mul_pos q p) (by positivity)).mpr (by linarith [mul_pos q p]))

