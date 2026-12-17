module

public import PermExit1P2.SwapBridge

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Swap
variable {m s : ℕ} {S : Flags m} {i j v : Fin m}

def exchange (i j : Fin m) (S : Flags m) := S.map (Equiv.swap i j).toEmbedding

theorem memFlip (k : Fin m) : k ∈ exchange i j S ↔ Equiv.swap i j k ∈ S := by
  simp [exchange]

theorem flipTwice (i j : Fin m) (S : Flags m) : exchange i j (exchange i j S) = S := by
  ext;rw [memFlip,memFlip,Equiv.swap_apply_self]

theorem flipSame (h : i ∈ S ↔ j ∈ S) : exchange i j S=S := by
  ext k;rw [memFlip]
  by_cases e : k=i
  · simp [e,h]
  by_cases d : k=j
  · simp [d,h]
  rw [Equiv.swap_apply_of_ne_of_ne e d]

theorem flipSum (i j : Fin m) (s : ℕ) (f : Flags m → ℝ) :
    ∑ S ∈ all m s, f (exchange i j S) = ∑ S ∈ all m s, f S := by
  refine sum_bij' (fun S _ => exchange i j S) (fun S _ => exchange i j S)
    ?_ ?_ (fun _ _ => flipTwice ..) (fun _ _ => flipTwice ..) (by intros;rfl)
  all_goals intro S h;simpa [memAll,exchange] using h

theorem flipThree (a : i ≠ j) (hi : v ≠ i) (hj : v ≠ j) (S : Flags m) :
    exchange i v (exchange j v (exchange i v S)) = exchange i j S := by
  ext k
  rw [memFlip,memFlip,memFlip,memFlip]
  by_cases b : k=i
  · simp [b,Equiv.swap_apply_of_ne_of_ne (Ne.symm a) (Ne.symm hj)]
  by_cases c : k=j
  · simp [c,Equiv.swap_apply_of_ne_of_ne (Ne.symm a) (Ne.symm hj)]
  by_cases d : k=v
  · simp [d,Equiv.swap_apply_of_ne_of_ne a (Ne.symm hi),Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [Equiv.swap_apply_of_ne_of_ne b d,Equiv.swap_apply_of_ne_of_ne c d,
    Equiv.swap_apply_of_ne_of_ne b d,Equiv.swap_apply_of_ne_of_ne b c]

def changeCount (s : ℕ) (f : Flags m → ℝ) (i j : Fin m) :=
  ∑ S ∈ all m s, |f S-f (exchange i j S)|

def influence (s : ℕ) (f : Flags m → ℝ) (i j : Fin m) :=
  changeCount s f i j / m.choose s

theorem changePos (s : ℕ) (f : Flags m → ℝ) (i j : Fin m) :
    0 ≤ changeCount s f i j := sum_nonneg (fun _ _ => abs_nonneg _)

theorem byThird (s : ℕ) (f : Flags m → ℝ) (i j v : Fin m) (z : i ≠ j) :
    changeCount s f i j ≤ 2*changeCount s f i v+changeCount s f j v := by
  by_cases a : v=i
  · subst v
    have h : changeCount s f j i = changeCount s f i j := by unfold changeCount exchange;rw [Equiv.swap_comm j i]
    rw [h];linarith [changePos s f i i]
  by_cases b : v=j
  · subst v;linarith [changePos s f i j,changePos s f j j]
  let D := fun (p q : Fin m) (U : Flags m) => |f U-f (exchange p q U)|
  have t : ∀ S, D i j S ≤ D i v S+D j v (exchange i v S)+D i v (exchange j v (exchange i v S)) := by
    intro S
    dsimp only [D];rw [flipThree z a b]
    exact (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)
  have g := sum_le_sum (s:=all m s) (fun S _ => t S)
  rw [sum_add_distrib,sum_add_distrib,flipSum i v s (D j v),
    flipSum i v s (fun S => D i v (exchange j v S)),flipSum j v s (D i v)] at g
  unfold changeCount
  dsimp only [D] at g
  linarith only [g]

