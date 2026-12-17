module

public import PermExit1P2.Hoeffding

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

/-- 命中与未命中各按剩余个数加权。单色时后面的回答已确定。 -/
def urn : ℕ → ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, _, f => f 0
  | _+1, 0, _, f => f 0
  | k+1, _+1, 0, f => f (k+1)
  | k+1, h+1, r+1, f =>
    let p := ((h:ℝ)+1)/(h+r+2:ℝ)
    p * urn k h (r+1) (fun i => f (i+1)) + (1-p) * urn k (h+1) r f

theorem urn_add_le (k h r : ℕ) (f g u : ℕ → ℝ)
    (he : ∀ i, f i ≤ g i + u i) : urn k h r f ≤ urn k h r g + urn k h r u := by
  induction k generalizing h r f g u with
  | zero => exact he 0
  | succ k ih =>
    cases h with
    | zero => exact he 0
    | succ h =>
      cases r with
      | zero => exact he (k+1)
      | succ r =>
        simp only [urn]
        let p := ((h:ℝ)+1)/(h+r+2:ℝ)
        have hp : p ≤ 1 := (div_le_one (by positivity : 0 < (h:ℝ)+r+2)).mpr (by linarith)
        have a := ih h (r+1) (fun i => f (i+1)) (fun i => g (i+1)) (fun i => u (i+1))
          (fun i => he (i+1))
        have b := ih (h+1) r f g u he
        linarith only [mul_le_mul_of_nonneg_left a (by unfold p; positivity : 0 ≤ p),
          mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hp)]

theorem urn_mgf (k h r : ℕ) (hk : k ≤ h+r) (t c : ℝ) :
    urn k h r (fun i => exp (t*i+c)) ≤
      exp (t*(k*h/((h:ℝ)+r))+c+k*t^2/8) := by
  induction k generalizing h r c with
  | zero => simp [urn]
  | succ k ih =>
    cases h with
    | zero =>
      simp only [urn, Nat.cast_zero, mul_zero, zero_div, zero_add, exp_le_exp]
      exact le_add_of_nonneg_right (by positivity)
    | succ h =>
      cases r with
      | zero =>
        have hn : 0 < (↑(h+1):ℝ) := by positivity
        rw [urn, Nat.cast_zero, add_zero, mul_div_cancel_right₀ _ hn.ne', exp_le_exp]
        exact le_add_of_nonneg_right (by positivity)
      | succ r =>
        have a := ih h (r+1) (by omega) (c+t)
        have b := ih (h+1) r (by omega) c
        let p := ((h:ℝ)+1)/(h+r+2:ℝ)
        let w := 1-(k:ℝ)/(h+r+1:ℝ)
        let m := t*((k+1:ℝ)*p)+c+k*t^2/8
        have hp : p ∈ Set.Icc (0:ℝ) 1 :=
          ⟨by unfold p; positivity, (div_le_one (by positivity : 0 < (h:ℝ)+r+2)).mpr (by linarith)⟩
        have hw : 0 ≤ w := by
          apply sub_nonneg.mpr
          apply (div_le_one (by positivity : 0 < (h:ℝ)+r+1)).mpr
          exact_mod_cast (show k ≤ h+r+1 by omega)
        have hw' : w ≤ 1 := sub_le_self _ (by positivity)
        have h₁ : t*(k*h/((h:ℝ)+↑(r+1)))+(c+t)+k*t^2/8 = m + t*w*(1-p) := by
          unfold m p w
          push_cast
          rw [← add_assoc (h:ℝ) r 1]
          field_simp
          ring
        have h₀ : t*(k*↑(h+1)/((↑(h+1):ℝ)+r))+c+k*t^2/8 = m + t*w*(0-p) := by
          unfold m p w
          push_cast
          rw [show (h:ℝ)+1+r=h+r+1 by ring]
          field_simp
          ring
        rw [h₁, exp_add] at a
        rw [h₀, exp_add] at b
        rw [urn]
        simp only [Nat.cast_add, Nat.cast_one]
        have hf : (fun i : ℕ => exp (t*((i:ℝ)+1)+c)) = fun i : ℕ => exp (t*i+(c+t)) := by
          funext i; ring_nf
        rw [hf]
        calc
          _ ≤ p*(exp m*exp (t*w*(1-p)))+(1-p)*(exp m*exp (t*w*(0-p))) :=
            add_le_add (mul_le_mul_of_nonneg_left a hp.1)
              (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hp.2))
          _ = exp m * (p*exp (t*w*(1-p))+(1-p)*exp (t*w*(0-p))) := by ring
          _ ≤ exp m * exp ((t*w)^2/8) :=
            mul_le_mul_of_nonneg_left (twoPoint p (t*w) hp) (exp_pos m).le
          _ ≤ _ := by
            rw [← exp_add, exp_le_exp, show (h:ℝ)+1+(r+1)=h+r+2 by ring]
            have he : (t*w)^2 ≤ t^2 := by
              rw [mul_pow]
              exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
            unfold m p
            rw [← mul_div_assoc]
            linarith

def hyperMean (N h k : ℕ) (f : ℕ → ℝ) := urn k h (N-h) f

def deviation (N h k : ℕ) (x : ℝ) :=
  hyperMean N h k fun i => if x ≤ |(i:ℝ) - k*h/(N:ℝ)| then 1 else 0

theorem hypergeomStrong (N h k : ℕ) (hn : 0 < N) (hh : h ≤ N) (hk : k ≤ N)
    (x : ℝ) (hx : 0 < x) :
    (k = 0 → deviation N h k x = 0) ∧
    (0 < k → deviation N h k x ≤ 2*exp (-2*x^2/k)) := by
  have _ := hn
  constructor
  · rintro rfl
    simp [deviation, hyperMean, urn, hx.not_ge]
  intro hk'
  let t := 4*x/k
  let m := k*h/(N:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have a := urn_mgf k h (N-h) (by omega) t (-t*m-t*x)
  have b := urn_mgf k h (N-h) (by omega) (-t) (t*m-t*x)
  have hm : (h:ℝ)+↑(N-h) = N := by rw [← Nat.cast_add, Nat.add_sub_of_le hh]
  rw [hm] at a b
  change _ ≤ exp (t*m + (-t*m-t*x)+k*t^2/8) at a
  change _ ≤ exp (-t*m + (t*m-t*x)+k*(-t)^2/8) at b
  have e : -t*x+k*t^2/8 = -2*x^2/k := by unfold t; field_simp; ring
  rw [show t*m + (-t*m-t*x)+k*t^2/8 = -t*x+k*t^2/8 by ring, e] at a
  rw [show -t*m + (t*m-t*x)+k*(-t)^2/8 = -t*x+k*t^2/8 by ring, e] at b
  rw [two_mul]
  refine le_trans (urn_add_le _ _ _ _ _ _ ?_) (add_le_add a b)
  intro i
  split
  next hi =>
    rcases le_abs.mp hi with hpos | hneg
    · apply le_add_of_le_of_nonneg _ (exp_pos _).le
      rw [one_le_exp_iff]
      change x ≤ (i:ℝ)-m at hpos
      nlinarith
    · apply le_add_of_nonneg_of_le (exp_pos _).le
      rw [one_le_exp_iff]
      change x ≤ -((i:ℝ)-m) at hneg
      nlinarith
  next => positivity

theorem hypergeomTail (N h k : ℕ) (hn : 0 < N) (hh : h ≤ N) (hk : k ≤ N)
    (x : ℝ) (hx : 0 < x) :
    (k = 0 → deviation N h k x = 0) ∧
    (0 < k → deviation N h k x ≤ 2*exp (-x^2/(2*k))) := by
  obtain ⟨hz,hs⟩ := hypergeomStrong N h k hn hh hk x hx
  refine ⟨hz, fun hp => (hs hp).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  field_simp
  nlinarith
