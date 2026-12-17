module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace PermR107Core
open Finset

/-- The step-two arm through layer a, including the endpoint. -/
def arm (f : ℕ → ℝ) : ℕ → ℝ
  := Nat.twoStepInduction (motive := fun _ => ℝ) (f 0) (f 1) (fun a x _ => x + f (a+2))

theorem arm_step (f : ℕ → ℝ) (a : ℕ) : arm f (a+2) = arm f a + f (a+2) := by
  simp only [arm, Nat.twoStepInduction]

/-- Arrow tails in an arm. This counts each occurrence, including a straddling tail. -/
def tails (p : ℕ → ℝ) : ℕ → ℝ
  := Nat.twoStepInduction (motive := fun _ => ℝ) 0 0 (fun a x _ => x + p a)

theorem tails_step (p : ℕ → ℝ) (a : ℕ) : tails p (a+2) = tails p a + p a := by
  simp only [tails, Nat.twoStepInduction]

theorem arm_pair (f : ℕ → ℝ) (a : ℕ) :
    arm f a + arm f (a+1) = ∑ j ∈ range (a+2), f j := by
  induction a with
  | zero => simp [arm, Nat.twoStepInduction, sum_range_succ]
  | succ a ih =>
    rw [sum_range_succ, ← ih, arm_step]
    ring

theorem tails_pair (p : ℕ → ℝ) (a : ℕ) :
    tails p a + tails p (a+1) = ∑ j ∈ range a, p j := by
  induction a with
  | zero => simp [tails, Nat.twoStepInduction]
  | succ a ih =>
    rw [sum_range_succ, ← ih, tails_step]
    ring

theorem odd_arm_multiplicity (p : ℕ → ℝ) (s : ℕ) :
    tails p s + tails p (2*s+1-s) + (tails p (s+1) + tails p (2*s+1-(s+1))) =
    2 * ∑ j ∈ range s, p j := by
  rw [show 2*s+1-s=s+1 by omega, show 2*s+1-(s+1)=s by omega, ← tails_pair]
  ring

theorem even_arm_multiplicity (p : ℕ → ℝ) {s : ℕ} (hs : 0 < s) :
    tails p s + tails p (2*s-s) + (tails p (s+1) + tails p (2*s-(s+1))) =
    2 * (∑ j ∈ range (s-1), p j) + p (s-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  rw [show 2*(t+1)-(t+1)=t+1 by omega, show 2*(t+1)-(t+1+1)=t by omega,
      Nat.succ_sub_one, ← tails_pair, tails_step]
  ring

/-- No boundary hypothesis at j=0 or 1 is needed, since the omitted ideal rank is nonnegative. -/
theorem arm_telescope (f W N pay : ℕ → ℝ) {a : ℕ}
    (hN : ∀ j ≤ a, 0 ≤ N j) (hf : ∀ j ≤ a, f j = W j - N j)
    (hpay : ∀ j, j+2 ≤ a → W j ≤ N (j+2) + pay j) :
    arm f a ≤ W a + tails pay a := by
  induction a using Nat.twoStepInduction with
  | zero => simp only [arm, tails, Nat.twoStepInduction, hf 0 le_rfl]; linarith [hN 0 le_rfl]
  | one => simp only [arm, tails, Nat.twoStepInduction, hf 1 le_rfl]; linarith [hN 1 le_rfl]
  | more a ih _ =>
    have h := ih (fun j hj => hN j (by omega)) (fun j hj => hf j (by omega))
      (fun j hj => hpay j (by omega))
    rw [arm_step, tails_step, hf _ le_rfl]
    linarith [hpay a le_rfl]

theorem arm_four_layers (f : ℕ → ℝ) {s n : ℕ} (hs : s+1 ≤ n)
    (hsym : ∀ j ≤ n, f (n-j) = f j) :
    arm f s + arm f (n-s) + (arm f (s+1) + arm f (n-(s+1))) =
    (∑ j ∈ range (n+1), f j) + f s + f (s+1) := by
  have hr : (∑ j ∈ range (n-s), f j) = ∑ j ∈ range (n-s), f (s+1+j) := by
    rw [← sum_range_reflect f (n-s)]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show n-s-1-j=n-(s+1+j) by omega, hsym _ (by omega)]
  have hl := sum_range_add f (s+1) (n-s)
  rw [show s+1+(n-s)=n+1 by omega, ← hr] at hl
  have h1 := arm_pair f (n-(s+1))
  rw [show n-(s+1)+1=n-s by omega, show n-(s+1)+2=n-s+1 by omega,
    sum_range_succ, hsym _ (by omega)] at h1
  have h2 := arm_pair f s
  rw [sum_range_succ] at h2
  linarith

/-- Ambient dimensions and actual, ideal and block-product increments are never identified. -/
def layerSize (n j : ℕ) : ℝ := n.choose j

def arrowPay (n : ℕ) (w : ℕ → ℝ) (V Y : ℕ → ℝ) (j : ℕ) : ℝ :=
  max (w j * V j / layerSize n j - w (j+2) * Y j / layerSize n (j+2)) 0

theorem layerSize_pos {n j : ℕ} (hj : j ≤ n) : 0 < layerSize n j := by
  unfold layerSize
  exact_mod_cast Nat.choose_pos hj

theorem injection_ceiling {n j : ℕ} {w V Y : ℕ → ℝ} (hj : j+2 ≤ n)
    (hw : 0 ≤ w (j+2)) (hV : 0 ≤ V j) (hinj : V j ≤ Y j) :
    arrowPay n w V Y j ≤
    max (w j - layerSize n j / layerSize n (j+2) * w (j+2)) 0 * V j / layerSize n j := by
  have h := layerSize_pos (show j ≤ n by omega)
  have ht := layerSize_pos hj
  refine max_le ?_ (by positivity)
  calc
    _ ≤ w j * V j / layerSize n j - w (j+2) * V j / layerSize n (j+2) :=
      sub_le_sub_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinj hw) ht.le) _
    _ = (w j - layerSize n j / layerSize n (j+2) * w (j+2)) * V j / layerSize n j := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hV) h.le

theorem free_straddling_arrow {s : ℕ} (hs : 0 < s) {w V Y : ℕ → ℝ}
    (hw : w (s-1) ≤ 1) (ht : w (s+1) = 1)
    (hV : 0 ≤ V (s-1)) (hi : V (s-1) ≤ Y (s-1)) :
    arrowPay (2*s) w V Y (s-1) = 0 := by
  have he : s-1+2=s+1 := by omega
  have h := injection_ceiling (n := 2*s) (j := s-1) (w := w)
    (by omega) (by rw [he,ht]; norm_num) hV hi
  have heq : layerSize (2*s) (s-1) = layerSize (2*s) (s+1) := by
    unfold layerSize
    rw [← Nat.choose_symm (show s+1 ≤ 2*s by omega), show 2*s-(s+1)=s-1 by omega]
  rw [he, ht, heq, div_self (layerSize_pos (show s+1 ≤ 2*s by omega)).ne',
    mul_one, max_eq_right (sub_nonpos.mpr hw), zero_mul, zero_div] at h
  exact le_antisymm h (le_max_right _ _)

end PermR107Core

namespace PermR107Core
open Finset

def weightMass (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range (n+1), w j * layerSize n j) / (2:ℝ)^n

/-- Proposition 1, with a single fixed ordered table. V, N, Y denote dimensions
of increments, ideal increments and product images. E is the raw endpoint
numerator supplied by endpoint_from_pullback (or any larger envelope). -/
theorem master_weighted_budget_dimensions {ι : Type*} [Fintype ι] {n s : ℕ}
    (hn : 2 ≤ n) (hs : s = n/2) (w : ℕ → ℝ)
    (hw : ∀ j ≤ n, 0 ≤ w j ∧ w j ≤ 1) (hsym : ∀ j ≤ n, w (n-j) = w j)
    (h₀ : w s = 1) (h₁ : w (s+1) = 1)
    (V N Y E : ι → ℕ → ℝ) (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ i j, 0 ≤ N i j)
    (hquot : ∀ j ≤ n, (∑ i, V i j) - ∑ i, N i j = layerSize n j ^ 2)
    (hideal : ∀ i j, j < s → Y i j ≤ N i (j+2))
    (hinj : ∀ i j, j < s → V i j ≤ Y i j)
    (hpair : ∀ e, e = s ∨ e = s+1 →
      (∑ i, V i e) + (∑ i, V i (n-e)) ≤ layerSize n e ^ 2 + ∑ i, E i e) :
    (2:ℝ)^(n-1) * weightMass n w ≤
      ∑ i, ((E i s / layerSize n s + E i (s+1) / layerSize n (s+1)) / 2 +
        ∑ j ∈ range s, arrowPay n w (V i) (Y i) j) := by
  let f := fun j => w j * layerSize n j
  let W := fun j => w j * (∑ i, V i j) / layerSize n j
  let I := fun j => w j * (∑ i, N i j) / layerSize n j
  let pay := fun j => ∑ i, arrowPay n w (V i) (Y i) j
  have hcs : ∀ j ≤ n, layerSize n (n-j) = layerSize n j := by
    intro j hj
    unfold layerSize
    rw [Nat.choose_symm hj]
  have hfs : ∀ j ≤ n, f (n-j) = f j := fun j hj => by
    unfold f
    rw [hsym _ hj, hcs _ hj]
  have ha : ∀ a ≤ s+1, arm f a ≤ W a + tails pay a := by
    intro a ha
    apply arm_telescope f W I pay
    · intro j hj
      exact div_nonneg (mul_nonneg (hw j (by omega)).1 (sum_nonneg (fun i _ => hN i j)))
        (layerSize_pos (by omega)).le
    · intro j hj
      unfold f W I
      rw [← sub_div, ← mul_sub, hquot j (by omega)]
      have hc := layerSize_pos (show j ≤ n by omega)
      field_simp
    · intro j hj
      unfold W I pay
      rw [mul_sum, sum_div, mul_sum, sum_div, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have hh := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hideal i j (by omega)) (hw (j+2) (by omega)).1)
        (layerSize_pos (show j+2 ≤ n by omega)).le
      have hm : w j * V i j / layerSize n j - w (j+2) * Y i j / layerSize n (j+2) ≤
          arrowPay n w (V i) (Y i) j := le_max_left _ _
      linarith
  have he : ∀ e, e = s ∨ e = s+1 →
      arm f e + arm f (n-e) ≤ f e + (∑ i, E i e) / layerSize n e +
        (tails pay e + tails pay (n-e)) := by
    intro e he
    have hc := layerSize_pos (show e ≤ n by omega)
    have hp := div_le_div_of_nonneg_right (hpair e he) hc.le
    have hw' : w e = 1 := he.elim (fun h => h ▸ h₀) (fun h => h ▸ h₁)
    have hwe : W e + W (n-e) ≤ f e + (∑ i, E i e) / layerSize n e := by
      unfold W f
      rw [hsym _ (by omega), hcs _ (by omega), hw', one_mul, one_mul, one_mul]
      rw [add_div, add_div, sq, mul_div_cancel_right₀ _ hc.ne'] at hp
      exact hp
    linarith [ha e (by omega), ha (n-e) (by omega)]
  have hm : tails pay s + tails pay (n-s) +
      (tails pay (s+1) + tails pay (n-(s+1))) = 2 * ∑ j ∈ range s, pay j := by
    rcases (show n = 2*s+1 ∨ n = 2*s by omega) with ho|hev
    · exact (by rw [ho]; exact odd_arm_multiplicity pay s)
    · have hz : pay (s-1) = 0 := by
        unfold pay
        refine sum_eq_zero (fun i _ => ?_)
        rw [hev]
        exact free_straddling_arrow (by omega) (hw _ (by omega)).2 h₁
          (hV i _) (hinj i _ (by omega))
      have hsum := sum_range_succ pay (s-1)
      rw [show s-1+1=s by omega, hz, add_zero] at hsum
      have hmult := even_arm_multiplicity pay (show 0 < s by omega)
      rw [hz, add_zero, ← hsum] at hmult
      rw [hev]
      exact hmult
  have hm' : (2:ℝ)^(n-1) * weightMass n w = (∑ j ∈ range (n+1), f j) / 2 := by
    change (2:ℝ)^(n-1) * ((∑ j ∈ range (n+1), f j) / 2^n) = _
    rw [show (2:ℝ)^n = 2^(n-1)*2 by rw [← pow_succ, show n-1+1=n by omega]]
    field_simp
  rw [hm', sum_add_distrib, ← sum_div, sum_add_distrib, ← sum_div, ← sum_div, sum_comm
    (s := univ) (t := range s)]
  change _ ≤ _ + ∑ j ∈ range s, pay j
  linarith [arm_four_layers f (s := s) (by omega) hfs, he s (.inl rfl), he (s+1) (.inr rfl)]

end PermR107Core
