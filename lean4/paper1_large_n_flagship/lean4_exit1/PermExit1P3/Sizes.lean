module

public import PermExit1P3.Board

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real

structure Tall (n : ℕ) : Prop where
  large : 1000000000000 ≤ n
  largeLog : 8000 < Real.log n

variable {n : ℕ}

theorem Tall.pos (h : Tall n) : (1:ℝ) < n := by
  exact_mod_cast (by have := h.large; omega : 1 < n)

theorem Tall.root (h : Tall n) : 5 * log n ≤ √n := by
  have p := h.pos
  rw [sqrt_eq_rpow]
  exact (logPower n (by linarith) h.largeLog).trans (rpow_le_rpow_of_exponent_le p.le (by norm_num))

theorem Tall.width (h : Tall n) :
    10 ≤ radius n ∧ radius n ≤ n/20 ∧ 0 < narrowRadius n ∧ narrowRadius n ≤ radius n := by
  have p := h.pos
  have pn : (0:ℝ) < n := by linarith
  have hq : (1000:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := by
    have a : (1000:ℝ)^4 ≤ n := by exact_mod_cast h.large
    have b := Real.rpow_le_rpow (by positivity) a (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1000)] at b
    norm_num at b
    exact b
  have hi := hq.trans (rpow_le_rpow_of_exponent_le p.le (by norm_num : (1:ℝ)/4 ≤ 3/4))
  have hl := mul_le_mul_of_nonneg_right hq (show 0 ≤ (n:ℝ)^(3/4:ℝ) by positivity)
  rw [← Real.rpow_add pn,show (1:ℝ)/4+3/4=1 by norm_num,Real.rpow_one] at hl
  have a : (radius n:ℝ) < 4*(n:ℝ)^(3/4:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have b : 4*(n:ℝ)^(3/4:ℝ) ≤ radius n := Nat.le_ceil _
  have u : 20*radius n ≤ n := by exact_mod_cast (show 20*(radius n:ℝ) ≤ n by linarith)
  refine ⟨by exact_mod_cast (show (10:ℝ) ≤ radius n by linarith), by omega,?_,?_⟩
  · have hlog : 0 < log n := by linarith [h.largeLog]
    exact Nat.ceil_pos.mpr (by positivity)
  · apply Nat.ceil_mono
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,← Real.rpow_natCast ((n:ℝ)^(3/4:ℝ)) _,← Real.rpow_mul pn.le]
    have e : (n:ℝ)^(3/2:ℝ) = (n:ℝ)*√n := by
      rw [sqrt_eq_rpow,show (3:ℝ)/2=1+1/2 by norm_num,rpow_add pn,rpow_one]
    rw [show (3:ℝ)/4 * (↑(2:ℕ):ℝ) = 3/2 by norm_num,e]
    nlinarith [mul_le_mul_of_nonneg_left h.root pn.le, mul_nonneg pn.le (Real.sqrt_nonneg (n:ℝ))]

theorem alignSpec {j l : ℕ} (h : j ≤ l) :
    j ≤ align j l ∧ align j l ≤ j+1 ∧ align j l ≤ l ∧ align j l % 2 = l%2 := by
  unfold align; omega

theorem Tall.window (h : Tall n) : WWindowBounds n := by
  have hn := h.large
  obtain ⟨u,k,v,e⟩ := h.width
  have p := h.pos
  have hp : (0:ℝ) < n := by linarith
  have atEnd (a : Bool) : n/2 ≤ endW n a ∧ endW n a ≤ n/2+1 := by
    unfold endW; split <;> omega
  have hl (a : Bool) : n/2-radius n ≤ headAt n (endW n a) ∧
      headAt n (endW n a) ≤ n/2-radius n+1 := by
    have t := alignSpec (show n/2-radius n ≤ endW n a by have := atEnd a; omega)
    exact ⟨t.1,t.2.1⟩
  refine ⟨by omega, Nat.choose_symm (Nat.div_le_self n 2) |>.symm, ⟨v,e,by omega⟩,
    ?_,?_,?_,?_,massW n (by omega)⟩
  · intro a
    have el := atEnd a
    have hu := hl a
    have hs : headAt n (endW n a) ≤ narrowHead n (endW n a) := by
      unfold narrowHead headAt align; omega
    have l : (7:ℝ)*n ≤ 16*((n:ℝ)-headAt n (endW n a)) := by
      have x : (16:ℝ)*headAt n (endW n a) ≤ 9*n := by exact_mod_cast
        (by omega : 16*headAt n (endW n a) ≤ 9*n)
      linarith
    have r : (7:ℝ)*n ≤ 16*headAt n (endW n a) := by exact_mod_cast
      (by omega : 7*n ≤ 16*headAt n (endW n a))
    refine ⟨by omega,hs,(alignSpec (by omega : n/2-narrowRadius n ≤ endW n a)).2.2.1,?_,?_⟩
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_le_iff₀ hp]; linarith
  · intro a
    have := atEnd a
    have := hl a
    dsimp only
    omega
  · intro a
    have := atEnd a
    have := hl a
    unfold cut
    dsimp only
    unfold align
    omega
  · intro a j hj high
    have := atEnd a
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have := hl a
    have l : (n:ℝ) ≤ 2*j+2*(radius n:ℝ)+1 := by exact_mod_cast
      (by omega : n ≤ 2*j+2*radius n+1)
    have r : 2*(j:ℝ) ≤ n := by exact_mod_cast (by omega : 2*j ≤ n)
    have a' : (radius n:ℝ) < 4*(n:ℝ)^(3/4:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    rw [Nat.cast_sub (by omega : 2 ≤ n-j), Nat.cast_sub (by omega),Nat.cast_ofNat]
    constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem Tall.boards (h : Tall n) : WBoardScale n := by
  have hn := h.large
  refine ⟨h.window,?_,by simp [primary,endW]; omega,?_⟩
  · intro a
    unfold endW
    split <;> apply nearBoard <;> omega
  · have p := h.pos
    have k : (0:ℝ) < n := by linarith
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp,
      Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith [h.root,h.largeLog,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]

end PermExit1P3
