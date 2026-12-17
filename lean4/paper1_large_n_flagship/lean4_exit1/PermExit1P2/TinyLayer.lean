module

public import PermExit1P2.LayerFactor

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}
open Filter
open scoped Topology

variable {n s : ℕ}

theorem spanBounds (p : (1:ℝ) ≤ n) :
    n < (smallSpan n+2)^2 ∧ (smallSpan n:ℝ) ≤ 2*√(n:ℝ) ∧ √(n:ℝ) ≤ power n 19 20 := by
  have a := Real.sqrt_le_sqrt p
  rw [Real.sqrt_one] at a
  have u : √(n:ℝ) < (smallSpan n:ℝ) := by
    unfold smallSpan
    push_cast
    exact Nat.lt_floor_add_one _
  have b : (smallSpan n:ℝ) ≤ √(n:ℝ)+1 := by
    unfold smallSpan
    push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  refine ⟨?_,by linarith,?_⟩
  · have j : (n:ℝ) < ((smallSpan n:ℝ)+2)^2 := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
    exact_mod_cast j
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le p (by norm_num)

theorem tinyRoom (p : (1:ℝ) ≤ n) (w : prefixRoom n 3 sam) (hs : window n s) :
    (n:ℝ)/8 ≤ s ∧ (s:ℝ)+smallSpan n+2+n/8 ≤ n ∧ s+smallSpan n+2 ≤ n ∧
    ∀ j ∈ Icc s (s+smallSpan n+1),
    0 < adjacentSize n j ∧ adjacentSize n j ≤ ⌊sam*n⌋₊ ∧ n.choose j ≤ 2*n.choose (j+1) := by
  have k := prefixSmall w
  have d := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) n)
    (show sam ≤ 1 by linarith [samHalfRange.2])
  obtain ⟨_,a,b⟩ := spanBounds p
  obtain ⟨l,r⟩ := abs_le.mp hs
  have g := Nat.cast_nonneg (α:=ℝ) (smallSpan n)
  have f : 0 ≤ power n 3 4 := by unfold power;positivity
  have h : s+smallSpan n+2 ≤ n := by
    exact_mod_cast (show (s:ℝ)+smallSpan n+2 ≤ n by norm_num at k;linarith)
  norm_num at k
  refine ⟨by linarith,by linarith,h,fun j hj => ?_⟩
  have u := (mem_Icc.mp hj).1
  have v := (mem_Icc.mp hj).2
  have i : (s:ℝ) ≤ j := by exact_mod_cast u
  have o : (j:ℝ) ≤ (s:ℝ)+smallSpan n+1 := by exact_mod_cast v
  have t := Nat.lt_floor_add_one (sam*n)
  have x : n ≤ 2*j+⌊sam*n⌋₊ := by
    exact_mod_cast (show (n:ℝ) ≤ 2*j+⌊sam*n⌋₊ by linarith)
  have y : 2*j+2 ≤ n+⌊sam*n⌋₊ := by
    exact_mod_cast (show (2:ℝ)*j+2 ≤ n+⌊sam*n⌋₊ by linarith)
  refine ⟨by unfold adjacentSize;split <;> omega,by unfold adjacentSize;split <;> omega,?_⟩
  have e := chooseStepReal (show j ≤ n by omega)
  have z : (j:ℝ)+1 ≤ 2*((n:ℝ)-j) := by linarith
  have m : (n.choose j:ℝ) ≤ 2*n.choose (j+1) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<j+1)
    linarith only [e,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) (n.choose j))]
  exact_mod_cast m

theorem tinyLoss (h : 4 ≤ n) (f : smallSpan n ≤ n) :
    2*smallSpan n*(n:ℝ)^(-98:ℤ) ≤ 1/2 := by
  have p : (4:ℝ) ≤ n := by exact_mod_cast h
  have m : (0:ℝ) < n := by linarith
  rw [zpow_neg,zpow_ofNat,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
  have a := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ n) (show 2 ≤ 98 by decide)
  nlinarith [show (smallSpan n:ℝ) ≤ n by exact_mod_cast f]

