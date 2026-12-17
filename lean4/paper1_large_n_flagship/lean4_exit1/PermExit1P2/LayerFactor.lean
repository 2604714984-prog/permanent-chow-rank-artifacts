module

public import PermExit1P2.Numeric
public import PermExit1P2.PrefixPlan

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}
open Filter
open scoped Topology

namespace Iteration

variable {n s h : ℕ}

theorem nearPower {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (hk : 2*k*x ≤ 1) :
    (1+x)^k ≤ 1+2*k*x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at hk ⊢
    have a := ih (by linarith)
    rw [pow_succ]
    linarith only [a,mul_le_mul_of_nonneg_right (a.trans (by linarith : 1+2*k*x ≤ 2)) hx]

def jump (n s : ℕ) := ((n:ℝ)-s)/((s:ℝ)+1)

theorem step (a : ℕ) (ha : s+a+1 ≤ n) :
    layerRatio n s (a+1) = layerRatio n s a*jump n (s+a) := by
  have h := chooseStepReal (show s+a ≤ n by omega)
  unfold layerRatio jump
  rw [← Nat.add_assoc,(eq_div_iff (by positivity : (↑(s+a:ℕ):ℝ)+1 ≠ 0)).mpr h]
  ring

theorem base (h : s ≤ n) : layerRatio n s 0 = 1 := by
  have p := Nat.choose_pos h
  unfold layerRatio
  rw [Nat.add_zero,div_self (by positivity)]

theorem pos {k : ℕ} (h : s+k ≤ n) : 0 < layerRatio n s k := by
  have u := Nat.choose_pos h
  have v := Nat.choose_pos (show s ≤ n by omega)
  unfold layerRatio
  positivity

theorem jumpPos (h : s+1 ≤ n) : 0 < jump n s := by
  have d : (s:ℝ) < n := by exact_mod_cast h
  exact div_pos (by linarith) (by positivity)

theorem pair (l : s+2 ≤ n) :
    layerRatio n s 2 = jump n s * jump n (s+1) := by
  rw [step 1 l,step 0 (by omega),base (by omega),Nat.add_zero,one_mul]

theorem jumpBound (p : (0:ℝ) < n) (x : ℝ) (hx : 8*(h:ℝ)/n ≤ x)
    (lo : (n:ℝ)/8 ≤ s) (hi : (s:ℝ)+h+n/8 ≤ n) :
    jump n s / jump n (s+h) ≤ (1+x)^2 := by
  have u : 0 < (n:ℝ)-↑(s+h:ℕ) := by push_cast;linarith
  have v : 0 < (s:ℝ)+1 := by positivity
  have a : (h:ℝ)/((n:ℝ)-↑(s+h:ℕ)) ≤ x := by
    apply le_trans _ hx
    rw [div_le_div_iff₀ u p]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) h)]
  have b : (h:ℝ)/((s:ℝ)+1) ≤ x := by
    apply le_trans _ hx
    rw [div_le_div_iff₀ v p]
    linarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) h), Nat.cast_nonneg (α:=ℝ) h]
  have id : jump n s / jump n (s+h) =
      (1+(h:ℝ)/((n:ℝ)-↑(s+h:ℕ)))*(1+(h:ℝ)/((s:ℝ)+1)) := by
    unfold jump
    field_simp
    push_cast
    ring
  rw [id,sq]
  have hj : 0 ≤ x := le_trans (by positivity) hx
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem pairBound (p : (0:ℝ) < n) (x : ℝ) (hx : 8*(h:ℝ)/n ≤ x)
    (lo : (n:ℝ)/8 ≤ s) (hi : (s:ℝ)+h+2+n/8 ≤ n) :
    layerRatio n s 2 / layerRatio n (s+h) 2 ≤ (1+x)^4 := by
  have ha : s+h+2 ≤ n := by exact_mod_cast (show (s:ℝ)+h+2 ≤ n by linarith)
  rw [pair (by omega),pair ha,mul_div_mul_comm,show s+h+1=s+1+h by omega,
    show 4=2+2 by decide,pow_add]
  exact mul_le_mul (jumpBound p x hx lo (by linarith))
    (jumpBound p x hx (by push_cast;linarith) (by push_cast;linarith))
    (div_nonneg (jumpPos (by omega)).le (jumpPos (by omega)).le) (sq_nonneg _)

