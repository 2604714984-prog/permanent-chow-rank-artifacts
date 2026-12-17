module

public import PermExit1P2.ReturnTilt

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

variable {e : EndPlan src} {n T H L : ℕ}

theorem shortChange (hn : (0:ℝ) < n) (ht : 16*(T:ℝ) ≤ n) :
    (1+8/(n:ℝ))^T ≤ 1+16*(T:ℝ)/n ∧
      1-8*(T:ℝ)/n ≤ (1-8/(n:ℝ))^T := by
  induction T with
  | zero => norm_num
  | succ i ih =>
    rw [Nat.cast_succ] at ht ⊢
    obtain ⟨a,b⟩ := ih (by linarith)
    have h : 0 ≤ 1-8/(n:ℝ) := sub_nonneg.mpr ((div_le_one hn).mpr
      (by linarith [Nat.cast_nonneg (α:=ℝ) i]))
    have d : (1+8/(n:ℝ))^i ≤ 2 := by
      linarith [(div_le_one hn).mpr (show 16*(i:ℝ) ≤ n by linarith)]
    rw [pow_succ,pow_succ (1-8/(n:ℝ))]
    constructor
    · have f := mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ 8/(n:ℝ))
      simp only [div_eq_mul_inv] at a f ⊢
      linarith only [a,f]
    · have f := mul_le_mul_of_nonneg_right b h
      have g : 0 ≤ 8*(i:ℝ)/n*(8/(n:ℝ)) := by positivity
      simp only [div_eq_mul_inv] at g f ⊢
      linarith only [f,g]

theorem normalReady (w : Ratio.wide n T H L) (hl : 1 ≤ L) (hn : (1:ℝ) ≤ n)
    (N : ℕ) (l : n ≤ N+T+H) (u : N ≤ n) (s : ℕ) (hs : window n s)
    (j : ℤ) (hj : |(j:ℝ)-N*(s:ℝ)/n| ≤ 2*power n 2 3) :
    0 ≤ j ∧ j+2 ≤ (N:ℤ) ∧ |(j:ℝ)-(N:ℝ)/2| ≤ 16*power n 3 4 := by
  have a := Ratio.wideSmall w hl
  have p : 1 ≤ power n 3 4 := Real.one_le_rpow hn (by norm_num)
  have g : power n 2 3 ≤ power n 3 4 := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have b : (n:ℝ) ≤ (N:ℝ)+T+H := by exact_mod_cast l
  have pn : (0:ℝ) < n := by linarith
  have d : (N:ℝ)/n ≤ 1 := (div_le_one pn).mpr (by exact_mod_cast u)
  have h : |(j:ℝ)-(N:ℝ)/2| ≤ 16*power n 3 4 := by
    have r : (j:ℝ)-(N:ℝ)/2 = (j-N*(s:ℝ)/n)+(N/n:ℝ)*(s-n/2:ℝ) := by field_simp;ring
    rw [r]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/n)]
    exact (add_le_add hj ((mul_le_of_le_one_left (abs_nonneg _) d).trans hs)).trans
      (by linarith)
  obtain ⟨x,y⟩ := abs_le.mp h
  have f := Nat.cast_nonneg (α:=ℝ) L
  have t := Nat.cast_nonneg (α:=ℝ) T
  exact ⟨by exact_mod_cast (show (0:ℝ) ≤ j by linarith),
    by exact_mod_cast (show (j:ℝ)+2 ≤ N by linarith),h⟩

theorem returnWeights (w : Ratio.wide n T H L) (hl : 1 ≤ L)
    (m u : ℕ) (r : reachable n T m u) :
    let a := ((m:ℝ)-u-2)/((m:ℝ)-u)
    let b := ((u:ℝ)+2)/u
    0 < a ∧ a ≤ 1 ∧ 1 ≤ b ∧ 1-8/(n:ℝ) ≤ a ∧ b ≤ 1+8/(n:ℝ) := by
  obtain ⟨_,_,_,d,g,_,_,_⟩ := Ratio.wideRoom w hl r
  have f : 16 ≤ (n:ℝ) := by
    have z := Ratio.wideSmall w hl
    have h : 0 ≤ power n 3 4 := by unfold power;positivity
    linarith [Nat.cast_nonneg (α:=ℝ) T,Nat.cast_nonneg (α:=ℝ) H,Nat.cast_nonneg (α:=ℝ) L]
  have a : (0:ℝ) < n := by linarith
  have b : 0 < (m:ℝ)-u := by linarith
  have c : (0:ℝ) < u := by linarith
  refine ⟨div_pos (by linarith) b,(div_le_one b).mpr (by linarith),
    (one_le_div c).mpr (by linarith),?_,?_⟩
  · rw [le_div_iff₀ b,sub_mul,one_mul,div_mul_eq_mul_div,sub_le_sub_iff_left,le_div_iff₀ a]
    linarith
  · rw [div_le_iff₀ c,add_mul,one_mul,div_mul_eq_mul_div,add_le_add_iff_left,le_div_iff₀ a]
    linarith

