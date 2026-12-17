module

public import PermExit1P2.BothNear
public import PermExit1P2.FinalQuad

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

namespace Ratio

variable {n m u T H L : ℕ}

def wide (n T H L : ℕ) : Prop :=
  1000*L*(4*power n 3 4+20+2*(T:ℝ)+L+H) ≤ n

theorem wideSmall (w : wide n T H L) (hl : 1 ≤ L) :
    1000*(4*power n 3 4+20+2*T+L+H) ≤ n := by
  have h : (1:ℝ) ≤ L := by exact_mod_cast hl
  have d : 0 ≤ power n 3 4 := by unfold power;positivity
  apply le_trans _ w
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem wideRoom (w : wide n T H L) (hl : 1 ≤ L) (r : reachable n T m u) :
    (n:ℝ)/2 ≤ m ∧ m ≤ n ∧ (n:ℝ) ≤ m+(T:ℝ) ∧
    (n:ℝ)/4 ≤ u ∧ (n:ℝ)/4 ≤ (m:ℝ)-u ∧
    H+2 ≤ u ∧ H+2+u ≤ m ∧ mixRoom m u L := by
  have d := wideSmall w hl
  have L₀ : (1:ℝ) ≤ L := by exact_mod_cast hl
  have L₁ : (0:ℝ) < L := by linarith
  have a : 0 ≤ power n 3 4 := by unfold power;positivity
  have b := Nat.cast_nonneg (α:=ℝ) T
  have c := Nat.cast_nonneg (α:=ℝ) H
  obtain ⟨l,s,z,h,hs,hz,eq,eq'⟩ := r
  have hr : (l:ℝ) ≤ T := by exact_mod_cast h
  have g : (z:ℝ) ≤ l := by exact_mod_cast hz
  have y : (0:ℝ) ≤ z := by positivity
  have e : (m:ℝ)+l = n := by exact_mod_cast eq
  have f : (u:ℝ)+z = s := by exact_mod_cast eq'
  obtain ⟨i,j⟩ := abs_le.mp hs
  have pm : (0:ℝ) < m := by linarith
  have x : (u:ℝ)-m/2 ≤ 4*power n 3 4+10+T := by linarith
  have x' : (m:ℝ)/2-u ≤ 4*power n 3 4+10+T := by linarith
  refine ⟨by linarith,by omega,by linarith,by linarith,by linarith,?_,?_,?_,?_⟩
  · exact_mod_cast (show (H:ℝ)+2 ≤ u by linarith)
  · exact_mod_cast (show (H:ℝ)+2+u ≤ m by linarith)
  · rw [abs_le]
    unfold wide at w
    have ac := mul_nonneg L₁.le a
    have bc := mul_nonneg L₁.le b
    have cc := mul_nonneg L₁.le c
    constructor
    · field_simp
      linarith only [mul_le_mul_of_nonneg_left x' L₁.le,d,w,ac,bc,cc,sq_nonneg (L:ℝ),L₁,a,b,c,e,hr]
    · field_simp
      linarith only [mul_le_mul_of_nonneg_left x L₁.le,d,w,ac,bc,cc,sq_nonneg (L:ℝ),L₁,a,b,c,e,hr]
  · intro k hk
    have u₁ : (k:ℝ)+1 ≤ L := by exact_mod_cast hk
    have hD : 0 < (m:ℝ)-1-u-k := by linarith
    refine ⟨hD,?_⟩
    have h₁ : (n:ℝ)/8 ≤ (m:ℝ)-1-u-k := by linarith
    have h₂ : ((u:ℝ)+k+1)-((m:ℝ)-1-u-k) ≤
        2*(4*power n 3 4+20+2*T+L+H) := by linarith
    rw [div_le_iff₀ hD,add_mul,one_mul,← sub_le_iff_le_add',one_div,inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    unfold wide at w
    linarith only [mul_le_mul_of_nonneg_right h₂ L₁.le,w,h₁,Nat.cast_nonneg (α:=ℝ) n]

