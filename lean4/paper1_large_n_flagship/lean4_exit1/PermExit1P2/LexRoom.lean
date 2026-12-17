module

public import PermExit1P2.LexProduct

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s : ℕ}

namespace Lex
open Initial
variable {Y : Space K n s} {R P S : Flags n} {r : History n} {i : Fin n}

variable {a : ℝ} {X : Space K n 1} {Z : Space K n (s+1)} {v : Cursor K n s} {d : ℕ}

def depth (n : ℕ) (a : ℝ) := ⌊a*n/32⌋₊
def batch (n : ℕ) (a : ℝ) := ⌊a*n/2⌋₊

structure Room (n s : ℕ) (a : ℝ) : Prop where
  rate : 0 < a
  small : a < 1/100
  positive : 1 ≤ depth n a
  near : 2*|(s:ℝ)-n/2|+depth n a+2 < a*n/4

theorem Room.numbers (p : Room n s a) :
    0 < (n:ℝ) ∧ 22*(depth n a:ℝ) ≤ n ∧ a*n ≤ 64*depth n a ∧
    a*n/4 ≤ (batch n a:ℝ)-1 ∧ depth n a+batch n a ≤ ⌊a*n⌋₊ ∧
    ⌊a*n⌋₊ ≤ n ∧ 1 < batch n a ∧ s < n ∧ (n:ℝ) ≤ 3*↑(n-s:ℕ) := by
  have hp := p.rate
  have u : (depth n a:ℝ) ≤ a*n/32 := Nat.floor_le (by positivity)
  have z : (batch n a:ℝ) ≤ a*n/2 := Nat.floor_le (by positivity)
  have k : (1:ℝ) ≤ depth n a := by exact_mod_cast p.positive
  have g : a*n/32 < (depth n a:ℝ)+1 := Nat.lt_floor_add_one _
  have f : a*n/2 < (batch n a:ℝ)+1 := Nat.lt_floor_add_one _
  have e := mul_le_mul_of_nonneg_right p.small.le (Nat.cast_nonneg (α:=ℝ) n)
  have t := p.near
  have i := le_abs_self ((s:ℝ)-n/2)
  have y : s < n := by exact_mod_cast (show (s:ℝ)<n by linarith)
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_,?_,?_,y,?_⟩
  · exact (Nat.le_floor_iff (by positivity : 0 ≤ a*n)).mpr (by push_cast;linarith)
  · exact_mod_cast ((Nat.floor_le (by positivity : 0 ≤ a*n)).trans (by linarith : a*n ≤ (n:ℝ)))
  · exact_mod_cast (show (1:ℝ)<batch n a by linarith)
  · rw [Nat.cast_sub y.le];linarith

theorem Room.window (p : Room n s a) (v : Cursor K n s) (ht : v.R.card ≤ depth n a)
    (u : v.hits.card ≤ s) :
    (n:ℝ)/2 ≤ v.m ∧ 0 < v.occupation ∧ v.occupation+1 < v.m ∧
    (v.m:ℝ)/3 ≤ v.occupation ∧ (v.m:ℝ)/3 ≤ (v.m:ℝ)-v.occupation-1 ∧
    0 < adjacentSize v.m v.occupation ∧ adjacentSize v.m v.occupation+1 ≤ batch n a := by
  obtain ⟨pn,hd,_,hb,_⟩ := p.numbers
  have g := mul_le_mul_of_nonneg_right p.small.le (Nat.cast_nonneg (α:=ℝ) n)
  have e : (v.m:ℝ)+v.R.card=n := by exact_mod_cast v.remaining
  have y : (v.occupation:ℝ)+v.hits.card=s := by exact_mod_cast Nat.sub_add_cancel u
  have j : (v.R.card:ℝ) ≤ depth n a := by exact_mod_cast ht
  have h : (v.hits.card:ℝ) ≤ v.R.card := by exact_mod_cast card_le_card v.subset
  have o := Nat.cast_nonneg (α:=ℝ) v.hits.card
  have f := p.near
  have l := le_abs_self ((s:ℝ)-n/2)
  have z := neg_le_abs ((s:ℝ)-n/2)
  have d : v.m+1 ≤ 2*v.occupation+batch n a := by
    exact_mod_cast (show (v.m:ℝ)+1 ≤ 2*v.occupation+batch n a by linarith)
  have b : 2*v.occupation+3 ≤ v.m+batch n a := by
    exact_mod_cast (show 2*(v.occupation:ℝ)+3 ≤ v.m+batch n a by linarith)
  refine ⟨by linarith,?_,?_,by linarith,by linarith,?_⟩
  · exact_mod_cast (show (0:ℝ)<v.occupation by linarith)
  · exact_mod_cast (show (v.occupation:ℝ)+1 < v.m by linarith)
  unfold adjacentSize
  split <;> omega

