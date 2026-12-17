module

public import PermExit1P2.ReadTree
public import PermExit1P2.Signed

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

theorem splitWeight (m w : ℕ) (lo : 0 < w) (hi : w < m) (x y : ℝ) :
    mixMean ((w:ℝ)/m) (x/(m-1).choose (w-1)) (y/(m-1).choose w) =
      (x+y)/m.choose w := by
  have p : 0 < (m:ℝ) := by exact_mod_cast lo.trans hi
  have a : 0 < ((m-1).choose (w-1):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have b : 0 < ((m-1).choose w:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have c : 0 < (m.choose w:ℝ) := by exact_mod_cast Nat.choose_pos hi.le
  have g := pinDen m (w-1) (by omega)
  rw [Nat.sub_add_cancel lo,Nat.cast_sub lo,Nat.cast_one,sub_add_cancel] at g
  have h : ((m-1).choose w:ℝ)*m = (m.choose w:ℝ)*((m:ℝ)-w) := by
    have h := Nat.choose_mul_succ_eq (m-1) w
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
    rw [← Nat.cast_sub hi.le]
    exact_mod_cast h
  unfold mixMean
  rw [add_div]
  congr 1
  · field_simp; linarith only [congrArg (· * x) g]
  · field_simp; linarith only [congrArg (· * y) h]

universe u
variable {K : Type u} [Field K] {n s : ℕ}

def Cursor.level (v : Cursor K n s) (j : ℕ) :=
  dim (v.pieces j)/Nat.choose v.m (v.occupation+j)

def Cursor.gap (v : Cursor K n s) (b : ℕ) := v.level b-v.level 0

def Cursor.shifted (v : Cursor K n s) (b : ℕ) := v.gap b+(2*(b:ℝ)+4)/n

def Cursor.present (v : Cursor K n s) (i : Fin n) (j : ℕ) :=
  dim (piece (v.pieces j) i true)/Nat.choose (v.m-1) (v.occupation+j-1)

def Cursor.absent (v : Cursor K n s) (i : Fin n) (j : ℕ) :=
  dim (piece (v.pieces j) i false)/Nat.choose (v.m-1) (v.occupation+j)

theorem Cursor.weighted (v : Cursor K n s) (i : Fin n) (j : ℕ)
    (lo : 0 < v.occupation) (hi : v.occupation+j < v.m) :
    localGap v.m v.occupation (v.present i) (v.absent i) j = v.level j := by
  unfold localGap present absent level
  rw [← Nat.cast_add,splitWeight _ _ (by omega) hi, pieceSplit]

theorem Cursor.childLevels (v : Cursor K n s) (i : Fin n) (hi : i ∈ v.free)
    (L : Parent K n) (cfg : TreeConfig n) (j : ℕ) (hu : 0 < v.occupation) :
    (v.read i hi true L cfg).level j = v.present i j ∧
    (v.read i hi false L cfg).level j = v.absent i j := by
  have hn : i ∉ v.R := fun h => mem_compl.mp hi (mem_union_left _ h)
  have hh : i ∉ v.hits := fun h => hn (v.subset h)
  unfold level present absent m occupation read
  simp only [ite_true, Bool.false_eq_true, ite_false,card_insert_of_notMem hh,card_insert_of_notMem hn]
  unfold occupation at hu
  rw [show s-(v.hits.card+1)+j=s-v.hits.card+j-1 by omega]
  exact ⟨rfl,rfl⟩

structure Cursor.LiveBand (v : Cursor K n s) (i : Fin n) (b : ℕ) : Prop where
  lower : 0 < v.occupation
  upper : v.occupation+b < v.m
  remaining : (n:ℝ)/2 ≤ v.m
  step : ReadBand v.m v.occupation (1/n) b (v.present i) (v.absent i)

theorem Cursor.liveExpected (v : Cursor K n s) (i : Fin n) (hi : i ∈ v.free)
    (L : Parent K n) (cfg : TreeConfig n) (b : ℕ) (h : v.LiveBand i b) :
    mixMean (v.occupation/(v.m:ℝ)) ((v.read i hi true L cfg).shifted b)
      ((v.read i hi false L cfg).shifted b) ≤
      (1+22*b/(n:ℝ))*v.shifted b - b*max (v.delta i 0) 0/n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := cfg.horizon;omega)
  have hm : (v.m:ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n v.R.card)
  have a := h.step.expected hn h.remaining hm
  dsimp only at a
  rw [v.weighted i b h.lower h.upper,v.weighted i 0 h.lower (by have := h.upper;omega)] at a
  unfold shifted gap
  rw [(v.childLevels i hi L cfg b h.lower).1,(v.childLevels i hi L cfg b h.lower).2,
    (v.childLevels i hi L cfg 0 h.lower).1,(v.childLevels i hi L cfg 0 h.lower).2]
  simpa only [mul_one_div, present, absent, delta] using a

theorem Cursor.justStoppedBound (v : Cursor K n s) (i : Fin n) (hi : i ∈ v.free)
    (L : Parent K n) (cfg : TreeConfig n) (b : ℕ) (h : v.LiveBand i b) (answer : Bool) :
    -(b:ℝ)/n ≤ (v.read i hi answer L cfg).gap b := by
  obtain ⟨a,d,_⟩ := h.step.segment b le_rfl
  unfold gap
  cases answer
  · rw [(v.childLevels i hi L cfg b h.lower).2,(v.childLevels i hi L cfg 0 h.lower).2]
    rw [neg_div,neg_le_iff_add_nonneg]
    simpa only [mul_one_div,add_comm] using d
  · rw [(v.childLevels i hi L cfg b h.lower).1,(v.childLevels i hi L cfg 0 h.lower).1]
    rw [neg_div,neg_le_iff_add_nonneg]
    simpa only [mul_one_div,add_comm] using a
