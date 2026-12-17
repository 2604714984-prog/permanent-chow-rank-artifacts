module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace PermExit1P3

def G (n : ℕ) : ℕ := 2 ^ (n - 1)
def cut (n : ℕ) : ℕ := 39 * n / 100
def center (n : ℕ) : ℕ := n.choose (n / 2)
def markedEnd (n : ℕ) : ℕ :=
  if n % 4 = 0 then n / 2 - 1 else if n % 4 = 3 then n / 2 + 1 else n / 2

def TailCoeff (n d : ℕ) : ℚ :=
  (G n - (d : ℚ)) * (Nat.pred (n / 2 + cut n)).choose (cut n) /
    (n.choose (cut n) : ℚ)^2

theorem chooseBlock (m n i j : ℕ) :
    m.choose i * n.choose j ≤ (m+n).choose (i+j) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun x : ℕ × ℕ => m.choose x.1 * n.choose x.2)
    (fun _ _ => Nat.zero_le _) (show (i,j) ∈ Finset.antidiagonal (i+j) by simp)

set_option maxRecDepth 4096 in
theorem seedBlock : 2^285 ≤ Nat.choose 300 117 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel

theorem cutLower (n : ℕ) : 2^(285*(n/300)) ≤ n.choose (cut n) := by
  by_cases h : n < 300
  · rw [Nat.div_eq_of_lt h, mul_zero, pow_zero]
    exact Nat.choose_pos (by unfold cut; omega)
  have ih := cutLower (n-300)
  have e : cut n = cut (n-300) + 117 := by unfold cut; omega
  rw [show 285 * (n / 300) = 285 * ((n-300) / 300) + 285 by omega, pow_add, e]
  exact (Nat.mul_le_mul ih seedBlock).trans (by
    simpa only [Nat.sub_add_cancel (show 300 ≤ n by omega)] using
      chooseBlock (n-300) 300 (cut (n-300)) 117)
termination_by n

theorem tailQuarter (n d : ℕ) (hn : 60000 ≤ n) : TailCoeff n d < 1/4 := by
  have hc : 0 < n.choose (cut n) := Nat.choose_pos (by unfold cut; omega)
  have hb : 4 * G n * (Nat.pred (n/2+cut n)).choose (cut n) < n.choose (cut n)^2 := by
    calc
      _ ≤ 2^2 * 2^(n-1) * 2^(Nat.pred (n/2+cut n)) :=
        Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ < (2^(285*(n/300)))^2 := by
        rw [← pow_add, ← pow_add, ← pow_mul]
        apply pow_lt_pow_right₀ (by decide : (1:ℕ) < 2)
        rw [Nat.pred_eq_sub_one]
        unfold cut
        omega
      _ ≤ _ := Nat.pow_le_pow_left (cutLower n) _
  unfold TailCoeff
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hb' : (4:ℚ) * G n * (Nat.pred (n/2+cut n)).choose (cut n) <
      (n.choose (cut n) : ℚ)^2 := by exact_mod_cast hb
  linarith [show (0:ℚ) ≤ d * ((Nat.pred (n/2+cut n)).choose (cut n) : ℚ) by positivity]

theorem strictC11 (n : ℕ) (hn : 60000 ≤ n) :
    TailCoeff n (center n) < 1/2 ∧ TailCoeff n (n.choose (markedEnd n)) < 1/4 :=
  ⟨(tailQuarter n _ hn).trans (by norm_num), tailQuarter n _ hn⟩

theorem splitC11 (n : ℕ) (hn : 4 ≤ n) (h : n % 4 = 0) :
    n.choose (markedEnd n) < center n ∧
    TailCoeff n (center n) < TailCoeff n (n.choose (markedEnd n)) := by
  have e : markedEnd n + 1 = n / 2 := by simp [markedEnd,h]; omega
  have lt : n.choose (markedEnd n) < center n := by
    have a := Nat.choose_succ_right_eq n (markedEnd n)
    rw [e] at a
    have b : n.choose (markedEnd n) * (n/2) <
        n.choose (markedEnd n) * (n - markedEnd n) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    rw [← a] at b
    exact lt_of_mul_lt_mul_right b (Nat.zero_le _)
  refine ⟨lt, ?_⟩
  unfold TailCoeff
  have hc : 0 < n.choose (cut n) := Nat.choose_pos (by unfold cut; omega)
  have hm : 0 < (Nat.pred (n/2+cut n)).choose (cut n) := Nat.choose_pos (by rw [Nat.pred_eq_sub_one]; omega)
  gcongr
end PermExit1P3
