module
public import PermR107Core.Tangent

@[expose] public section
namespace PermR107Core.Rademacher

/-- Expectation over n independent fair signs, conditioning on the last sign. -/
def avg (n : ℕ) (f : ℤ → ℚ) : ℚ :=
  ((fun (g : ℤ → ℚ) (z : ℤ) => (g (z+1) + g (z-1))/2)^[n]) f 0

theorem avg_zero (f : ℤ → ℚ) : avg 0 f = f 0 := rfl

theorem avg_succ (n : ℕ) (f : ℤ → ℚ) :
    avg (n+1) f = avg n (fun z => (f (z+1) + f (z-1))/2) := rfl

theorem avg_add (n : ℕ) (f g : ℤ → ℚ) :
    avg n (fun z => f z + g z) = avg n f + avg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [avg_succ, ← ih]
    congr 1
    funext z
    ring

theorem avg_scale (n : ℕ) (r : ℚ) (f : ℤ → ℚ) :
    avg n (fun z => r * f z) = r * avg n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [avg_succ, ← ih]
    congr 1
    funext z
    ring

theorem avg_nonneg (n : ℕ) (f : ℤ → ℚ) (hf : ∀ z, 0 ≤ f z) : 0 ≤ avg n f := by
  induction n generalizing f with
  | zero => exact hf 0
  | succ n ih =>
    rw [avg_succ]
    exact ih _ (fun z => div_nonneg (add_nonneg (hf _) (hf _)) (by norm_num))

theorem avg_parity (n : ℕ) (f : ℤ → ℚ) (hf : ∀ z : ℤ, z % 2 = (n : ℤ) % 2 → f z = 0) :
    avg n f = 0 := by
  induction n generalizing f with
  | zero => exact hf 0 rfl
  | succ n ih =>
    rw [avg_succ]
    apply ih
    intro z hz
    rw [hf (z+1) (by omega), hf (z-1) (by omega)]
    norm_num

theorem discrete_parts (n : ℕ) (f : ℤ → ℚ) :
    avg (n+1) (fun z => (z : ℚ) * f z) =
      (n+1 : ℚ) * avg n (fun z => (f (z+1) - f (z-1))/2) := by
  induction n generalizing f with
  | zero => norm_num [avg_succ, avg_zero]; ring
  | succ n ih =>
    let g := fun z : ℤ => (f (z+1) + f (z-1))/2
    let d := fun z : ℤ => (f (z+1) - f (z-1))/2
    have he : avg (n+1) d = avg n (fun z => (g (z+1)-g (z-1))/2) := by
      rw [avg_succ]
      congr 1
      funext z
      dsimp [g,d]
      rw [add_sub_cancel_right, sub_add_cancel]
      ring
    have hx : avg (n+1+1) (fun z => (z : ℚ) * f z) =
        avg (n+1) (fun z => (z : ℚ) * g z) + avg (n+1) d := by
      rw [avg_succ, ← avg_add]
      congr 1
      funext z
      dsimp [g,d]
      push_cast
      ring
    rw [hx, ih g, ← he]
    change _ = ((↑(n+1) : ℚ)+1) * avg (n+1) d
    push_cast
    ring

def δ (z : ℤ) : ℚ := if z = 0 then 1 else 0
def sgn (z : ℤ) : ℚ := if 0 < z then 1 else if z < 0 then -1 else 0
def moment (k n : ℕ) := avg n fun z => |(z : ℚ)| ^ k
def parity (n : ℕ) : ℚ := if n % 2 = 0 then 1 else 0

theorem abs_parts (n : ℕ) :
    moment 1 (n+1) = (n + 1 : ℚ) * (avg n δ + avg (n+1) δ) := by
  have h : (fun z : ℤ => |(z : ℚ)| ^ 1) = (fun z : ℤ => (z : ℚ) * sgn z) := by
    funext z
    rcases lt_trichotomy z 0 with hz|hz|hz
    · simp [sgn, hz, hz.not_gt, abs_of_neg (show (z : ℚ) < 0 by exact_mod_cast hz)]
    · simp [hz]
    · simp [sgn, hz, abs_of_pos (show 0 < (z : ℚ) by exact_mod_cast hz)]
  rw [moment, h, discrete_parts, avg_succ, ← avg_add]
  congr 2
  funext z
  unfold sgn δ
  split_ifs <;> first | omega | norm_num

theorem zero_mass (n : ℕ) : (n : ℚ) * avg n δ = parity n * moment 1 n := by
  have hz (m : ℕ) (hm : m % 2 ≠ 0) : avg m δ = 0 :=
    avg_parity m _ fun z h => by simp [δ, show z ≠ 0 by omega]
  unfold parity
  split
  · rename_i he
    cases n with
    | zero => norm_num [moment, avg_succ, avg_zero]
    | succ n =>
      rw [abs_parts, hz n (by omega)]
      push_cast
      ring
  · rename_i ho
    rw [hz n ho, mul_zero, zero_mul]

theorem step1 (n : ℕ) :
    moment 1 (n+1) = moment 1 n + avg n δ := by
  have he (z : ℤ) : (|(↑(z+1) : ℚ)| ^ 1 + |(↑(z-1) : ℚ)| ^ 1) / 2 =
      |(z : ℚ)| ^ 1 + δ z := by
    rcases lt_trichotomy z 0 with h|h|h
    · rw [abs_of_nonpos (by exact_mod_cast (show z+1 ≤ 0 by omega)),
        abs_of_nonpos (by exact_mod_cast (show z-1 ≤ 0 by omega)),
        abs_of_nonpos (by exact_mod_cast h.le), δ, ite_eq_right h.ne]
      push_cast
      ring
    · norm_num [h, δ]
    · rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ z+1 by omega)),
        abs_of_nonneg (by exact_mod_cast (show 0 ≤ z-1 by omega)),
        abs_of_nonneg (by exact_mod_cast h.le), δ, ite_eq_right h.ne']
      push_cast
      ring
  unfold moment
  rw [avg_succ]
  simp only [he, avg_add]

theorem step3 (n : ℕ) :
    moment 3 (n+1) = moment 3 n + 3 * moment 1 n + avg n δ := by
  have he (z : ℤ) : (|(↑(z+1) : ℚ)| ^ 3 + |(↑(z-1) : ℚ)| ^ 3) / 2 =
      |(z : ℚ)| ^ 3 + 3 * |(z : ℚ)| ^ 1 + δ z := by
    rcases lt_trichotomy z 0 with h|h|h
    · rw [abs_of_nonpos (by exact_mod_cast (show z+1 ≤ 0 by omega)),
        abs_of_nonpos (by exact_mod_cast (show z-1 ≤ 0 by omega)),
        abs_of_nonpos (by exact_mod_cast h.le), δ, ite_eq_right h.ne]
      push_cast
      ring
    · norm_num [h, δ]
    · rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ z+1 by omega)),
        abs_of_nonneg (by exact_mod_cast (show 0 ≤ z-1 by omega)),
        abs_of_nonneg (by exact_mod_cast h.le), δ, ite_eq_right h.ne']
      push_cast
      ring
  unfold moment
  rw [avg_succ]
  simp only [he, avg_add, avg_scale]

theorem step5 (n : ℕ) :
    moment 5 (n+1) = moment 5 n + 5 * moment 1 n + 10 * moment 3 n + avg n δ := by
  have he (z : ℤ) : (|(↑(z+1) : ℚ)| ^ 5 + |(↑(z-1) : ℚ)| ^ 5) / 2 =
      |(z : ℚ)| ^ 5 + 5 * |(z : ℚ)| ^ 1 + 10 * |(z : ℚ)| ^ 3 + δ z := by
    rcases lt_trichotomy z 0 with h|h|h
    · rw [abs_of_nonpos (by exact_mod_cast (show z+1 ≤ 0 by omega)),
        abs_of_nonpos (by exact_mod_cast (show z-1 ≤ 0 by omega)),
        abs_of_nonpos (by exact_mod_cast h.le), δ, ite_eq_right h.ne]
      push_cast
      ring
    · norm_num [h, δ]
    · rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ z+1 by omega)),
        abs_of_nonneg (by exact_mod_cast (show 0 ≤ z-1 by omega)),
        abs_of_nonneg (by exact_mod_cast h.le), δ, ite_eq_right h.ne']
      push_cast
      ring
  unfold moment
  rw [avg_succ]
  simp only [he, avg_add, avg_scale]

theorem step7 (n : ℕ) :
    moment 7 (n+1) = moment 7 n + 7 * moment 1 n + 35 * moment 3 n + 21 * moment 5 n + avg n δ := by
  have he (z : ℤ) : (|(↑(z+1) : ℚ)| ^ 7 + |(↑(z-1) : ℚ)| ^ 7) / 2 =
      |(z : ℚ)| ^ 7 + 7 * |(z : ℚ)| ^ 1 + 35 * |(z : ℚ)| ^ 3 + 21 * |(z : ℚ)| ^ 5 + δ z := by
    rcases lt_trichotomy z 0 with h|h|h
    · rw [abs_of_nonpos (by exact_mod_cast (show z+1 ≤ 0 by omega)),
        abs_of_nonpos (by exact_mod_cast (show z-1 ≤ 0 by omega)),
        abs_of_nonpos (by exact_mod_cast h.le), δ, ite_eq_right h.ne]
      push_cast
      ring
    · norm_num [h, δ]
    · rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ z+1 by omega)),
        abs_of_nonneg (by exact_mod_cast (show 0 ≤ z-1 by omega)),
        abs_of_nonneg (by exact_mod_cast h.le), δ, ite_eq_right h.ne']
      push_cast
      ring
  unfold moment
  rw [avg_succ]
  simp only [he, avg_add, avg_scale]


theorem abs_pos {n : ℕ} (hn : 0 < n) : 0 < moment 1 n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with h|h
    · norm_num [h, moment, avg_succ, avg_zero]
    rw [step1]
    exact add_pos_of_pos_of_nonneg (ih (Nat.pos_of_ne_zero h))
      (avg_nonneg _ _ (fun z => by unfold δ; split <;> norm_num))

def ratio (k n : ℕ) := moment k n / moment 1 n

theorem normalized_step {n k : ℕ} {x : ℚ} (hn : 0 < n)
    (hs : moment k (n+1) = x * moment 1 n + avg n δ) :
    ((n : ℚ) + parity n) * ratio k (n+1) = n * x + parity n := by
  have h := abs_pos hn
  have h' := abs_pos (Nat.succ_pos n)
  have he : ((n : ℚ) + parity n) * moment 1 n = n * moment 1 (n+1) := by
    rw [step1]
    linarith only [zero_mass n]
  apply mul_right_cancel₀ h.ne'
  rw [ratio, mul_right_comm, he, mul_assoc, mul_div_cancel₀ _ h'.ne', hs]
  linarith only [zero_mass n]

theorem odd_moment_recurrence {n : ℕ} (hn : 0 < n) :
    ((n : ℚ) + parity n) * ratio 3 (n+1) = n * (ratio 3 n + 3) + parity n ∧
    ((n : ℚ) + parity n) * ratio 5 (n+1) =
      n * (ratio 5 n + 10 * ratio 3 n + 5) + parity n ∧
    ((n : ℚ) + parity n) * ratio 7 (n+1) =
      n * (ratio 7 n + 21 * ratio 5 n + 35 * ratio 3 n + 7) + parity n := by
  have h := abs_pos hn
  refine ⟨normalized_step hn ?_, normalized_step hn ?_, normalized_step hn ?_⟩
  · rw [step3, ratio]
    field_simp
  · rw [step5, ratio, ratio]
    field_simp
    ring
  · rw [step7, ratio, ratio, ratio]
    field_simp
    ring

def bFormula (n : ℕ) : ℚ := if n % 2 = 0 then 2*n else 2*n - 1
def cFormula (n : ℕ) : ℚ := if n % 2 = 0 then 8*(n:ℚ)^2 - 8*n else 8*(n:ℚ)^2 - 12*n + 5
def dFormula (n : ℕ) : ℚ :=
  if n % 2 = 0 then 48*(n:ℚ)^3 - 128*(n:ℚ)^2 + 96*n
  else 48*(n:ℚ)^3 - 152*(n:ℚ)^2 + 166*n - 61

theorem odd_moment_formula {n : ℕ} (hn : 0 < n) :
    ratio 3 n = bFormula n ∧ ratio 5 n = cFormula n ∧ ratio 7 n = dFormula n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with h|h
    · norm_num [h, ratio, moment, avg_succ, avg_zero, bFormula, cFormula, dFormula]
    have hn' := Nat.pos_of_ne_zero h
    obtain ⟨h3,h5,h7⟩ := odd_moment_recurrence hn'
    obtain ⟨b,c,d⟩ := ih hn'
    rw [b] at h3
    rw [b,c] at h5
    rw [b,c,d] at h7
    have hp : 0 < (n : ℚ) + parity n := add_pos_of_pos_of_nonneg (by positivity)
      (by unfold parity; split <;> norm_num)
    refine ⟨mul_left_cancel₀ hp.ne' ?_,mul_left_cancel₀ hp.ne' ?_,mul_left_cancel₀ hp.ne' ?_⟩
    all_goals
      first | rw [h3] | rw [h5] | rw [h7]
      unfold parity
      simp only [bFormula, cFormula, dFormula]
      split_ifs <;> first | omega | (push_cast; ring)

theorem odd_moment_bounds {n : ℕ} (hn : 0 < n) :
    ratio 3 n ≤ 2 * (n : ℚ) ∧ ratio 5 n ≤ 8 * (n : ℚ)^2 ∧
      ratio 7 n ≤ 48 * (n : ℚ)^3 := by
  obtain ⟨b,c,d⟩ := odd_moment_formula hn
  rw [b,c,d]
  have h : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left h (show (0 : ℚ) ≤ n by positivity)
  unfold bFormula cFormula dFormula
  split <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg ((n : ℚ) - 1)]

end PermR107Core.Rademacher
