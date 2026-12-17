module

public import PermExit1P2.OrderLoss
public import PermExit1P2.AnswerOrder

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s b t : ℕ} {c : ℝ}

namespace Initial

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
    {Y : Space K n A.s} {v : Cursor K n A.s} {R : Flags n} {r : History n}

theorem Regular.coeffs (a : Regular A R v) (p : PrefixScale n b c) (w : prefixRoom n b c)
    (ht : R.card ≤ horizon n) :
    (n:ℝ)/2 ≤ v.m ∧ ∀ j : ℕ, j < b →
      (v.m:ℝ)/3 ≤ (v.occupation:ℝ)+j ∧ (v.m:ℝ)/3 ≤ (v.m:ℝ)-v.occupation-j-1 := by
  have e : (v.m:ℝ)+v.R.card = n := by exact_mod_cast v.remaining
  have u : (v.occupation:ℝ)+v.hits.card=A.s := by
    exact_mod_cast (Nat.sub_add_cancel a.2.1)
  have i : (v.R.card:ℝ) ≤ prefixLimit n := by rw [a.1];exact_mod_cast ht.trans (bound p).1
  have h : (v.hits.card:ℝ) ≤ v.R.card := by exact_mod_cast card_le_card v.subset
  have g : c ≤ 1 := by rcases p.fixed.2 with t|t <;> linarith [samHalfRange.2]
  have x := (prefixSmall w).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) g)
  have y : (prefixLimit n:ℝ) ≤ 3*power n 19 20 := Nat.floor_le (by unfold power;positivity)
  have t : 0 ≤ power n 3 4 := by unfold power;positivity
  have z : 0 ≤ power n 19 20 := by unfold power;positivity
  obtain ⟨l,r⟩ := abs_le.mp A.valid.2
  have o := Nat.cast_nonneg (α:=ℝ) v.hits.card
  have m := Nat.cast_nonneg (α:=ℝ) b
  refine ⟨by linarith,fun j hj => ?_⟩
  have k : (j:ℝ)+1 ≤ b := by exact_mod_cast hj
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem Regular.low (a : Regular A R v) (p : PrefixScale n b c)
    (laws : P2SliceInterface A) (ht : R.card ≤ horizon n) : 0 ≤ v.gap b+b*loss L c R := by
  have z := a.range p ht
  suffices ∀ j : ℕ, j ≤ b → v.level 0 ≤ v.level j+j*loss L c R by
    unfold Cursor.gap;linarith [this b le_rfl]
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨l,h⟩ := z.2.2 (v.occupation+j) (mem_Icc.mpr (by omega))
    have f := (a.2.2.adjacent laws a.2.1 j (by have := z.2.1;omega))
    rw [a.1] at f
    have u := (repinned L p ht l h).1
    rw [Nat.cast_succ]
    linarith [ih (by omega)]

theorem Regular.children (a : Regular A R v) (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (ht : R.card < horizon n) (i : Fin n) (hi : i ∉ R) (j : ℕ) (hj : j < b) :
    0 ≤ v.present i (j+1)-v.present i j+loss L c R ∧
    0 ≤ v.absent i (j+1)-v.absent i j+loss L c R := by
  have lo : 0 < v.occupation := by have := (a.range p ht.le).1;omega
  have hv : i ∉ v.R := a.1.symm ▸ hi
  have e : ∀ z : Bool, let u := move v i z; 0 ≤ u.level (j+1)-u.level j+loss L c R := by
    intro z
    let u := move v i z
    have o := a.next laws lo i hi z
    have g := o.range p (by rw [card_insert_of_notMem hi];omega)
    obtain ⟨f,h⟩ := g.2.2 (u.occupation+j) (mem_Icc.mpr (by change u.occupation ≤ u.occupation+j ∧ u.occupation+j ≤ u.occupation+b;omega))
    have l := o.2.2.adjacent laws o.2.1 j (by have := g.2.1;omega)
    rw [o.1] at l
    have k := l.trans (add_le_add le_rfl ((repinned L p ht.le f h).2.1 i hi))
    dsimp only
    linarith only [k]
  rw [← (moveLevel v i hv lo j).1,← (moveLevel v i hv lo j).2,
    ← (moveLevel v i hv lo (j+1)).1,← (moveLevel v i hv lo (j+1)).2]
  exact ⟨e true,e false⟩

