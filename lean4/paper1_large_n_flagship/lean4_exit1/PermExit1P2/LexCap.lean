module

public import PermExit1P2.LexOrder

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


theorem scaled {w x : ℝ} (p : Room n s a) (hx : 0 ≤ x) (b : x ≤ w) :
    34*n*(n*(x/depth n a)) ≤ 6528/a*w*↑(n-s:ℕ) := by
  obtain ⟨hn,_,k,_,_,_,_,_,j⟩ := p.numbers
  have pa := p.rate
  have pk : (0:ℝ) < depth n a := by exact_mod_cast p.positive
  have t := mul_le_mul j k (by positivity) (by positivity)
  have e := mul_le_mul t b hx (by positivity)
  field_simp
  linarith only [e]

theorem startAmount (p : Room n s a) (r : History n) (Y : Space K n s) (Z : Space K n (s+1)) :
    Swap.forward n s (mark r Y) (mark r Z) =
      amount r (start Y Z)/↑(n-s:ℕ) := by
  have h := p.numbers.2.2.2.2.2.2.2.1
  have y := Nat.choose_pos h.le
  have k := Nat.sub_pos_of_lt h
  rw [forwardSum,Swap.edges]
  simp only [amount,words,start,Cursor.m,Cursor.occupation,compl_empty,card_empty,Nat.sub_zero,
    Nat.add_zero]
  field_simp

theorem cap (law : Neighbor X s) (p : Room n s a) (inc : acts X ∅ Y Z)
    {w : ℝ} (avg : avgDefect X ⌊a*n⌋₊ ≤ w) :
    ∃ r : History n, r.Nodup ∧ r.toFinset=univ ∧
    Swap.forward n s (mark r Y) (mark r Z) ≤ 6528/a*(density Z-density Y+224/(a^2*n)*w) := by
  obtain ⟨L,m⟩ := represent X
  obtain ⟨r,hr,un,k⟩ := initialOrder m law p inc
  obtain ⟨_,_,_,_,g,v,f,hs,_⟩ := p.numbers
  have h : 0 < (↑(n-s:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hs
  refine ⟨r,hr,un,?_⟩
  rw [startAmount p,(div_le_iff₀ h)]
  refine k.trans (scaled p ?_ ?_)
  · have u := (rootValid inc).low m law p (d:=depth n a) (by simp)
    simp [start,Cursor.gap,Cursor.level,Cursor.m,Cursor.occupation] at u
    unfold density
    linarith only [u,reservePos L a (depth n a) ∅]
  have t := totalMono L (∅ : Flags n) (k:=batch n a+depth n a) (j:=⌊a*n⌋₊)
    (by omega) (by omega) (by simpa)
  rw [m.total ⌊a*n⌋₊] at t
  apply add_le_add le_rfl
  rw [reserve,costUnit,← mul_assoc,← mul_div_assoc,show (7:ℝ)*32=224 by norm_num]
  exact mul_le_mul_of_nonneg_left (t.trans avg) (by positivity)

