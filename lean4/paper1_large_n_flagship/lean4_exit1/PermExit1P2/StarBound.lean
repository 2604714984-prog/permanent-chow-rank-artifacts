module

public import PermExit1P2.StarSides
public import PermExit1P2.CommonLex

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Swap
variable {m s : ℕ} {S : Flags m} {i j v : Fin m}

theorem crossSet (_a : i ∉ S) (b : j ∈ S) :
    insert j (exchange i j S) = insert i S := by
  ext k
  by_cases h : k=j
  · simp [h,b]
  by_cases g : k=i
  · simp [g,memFlip,b]
  simp [g,h,memFlip,Equiv.swap_apply_of_ne_of_ne g h]

theorem compareOut (s : ℕ) (i : Fin m) (f g : Flags m → ℝ) :
    out s i (fun S j => |f S-f (exchange i j S)|) ≤
      2*out s i (fun S _ => max (f S-g (insert i S)) 0) +
      2*incoming s i (fun T j => max (g (insert j T)-f T) 0) +
      incoming s i (fun T _ => f T) - out s i (fun S _ => f S) := by
  rw [← outDual,← outDual]
  unfold out
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum (fun j _ => ?_)
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun S _ => ?_
  by_cases e : i ∉ S ∧ j ∈ S
  · simp only [ite_eq_left e,crossSet e.1 e.2]
    apply abs_le.mpr
    constructor <;> linarith only [le_max_left (f S-g (insert i S)) 0,
      le_max_left (g (insert i S)-f (exchange i j S)) 0,le_max_right (f S-g (insert i S)) 0,
      le_max_right (g (insert i S)-f (exchange i j S)) 0]
  simp [e]

theorem reverseCount (s : ℕ) (i : Fin m) (f g : Flags m → ℝ) :
    incoming s i (fun T j => max (g (insert j T)-f T) 0) ≤
      boundary m s (fun S T => max (g T-f S) 0) := by
  unfold incoming boundary
  rw [sum_comm]
  refine sum_le_sum fun S h => ?_
  rw [Lex.upWords h (fun T => max (g T-f S) 0)]
  refine sum_le_sum fun j _ => ?_
  by_cases b : j ∈ S
  · simp [b]
  simp only [b,not_false_eq_true,and_true,ite_false]
  split <;> simp

theorem starBound (s : ℕ) (i : Fin m) (f g : Flags m → ℝ) (hs : s ≤ m) :
    ∑ j, changeCount s f i j ≤
      4*s*(∑ S ∈ all m s, if i ∈ S then 0 else max (f S-g (insert i S)) 0) +
      4*boundary m s (fun S T => max (g T-f S) 0) +
      2*(m*(∑ S ∈ all m s, if i ∈ S then f S else 0)-s*volume (all m s) f) := by
  have t := compareOut s i f g
  rw [outCount,inCount,outCount,Nat.cast_sub hs] at t
  have e : (∑ S ∈ all m s, if i ∈ S then 0 else f S) =
      volume (all m s) f - (∑ S ∈ all m s, if i ∈ S then f S else 0) := by
    rw [volume,← sum_sub_distrib];exact sum_congr rfl (by intros;split <;> simp)
  rw [e] at t
  rw [eachWay]
  linarith only [t,reverseCount s i f g]

