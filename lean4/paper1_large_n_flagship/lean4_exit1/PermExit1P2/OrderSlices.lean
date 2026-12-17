module

public import PermExit1P2.OrderLaw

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

def layers (A : LocalInput I L n2) (Y : Space K n A.s) : ∀ j, Space K n (A.s+j)
  | 0 => Y
  | j+1 => map₂ (I.mul 1 (A.s+j)) A.X (layers A Y j)

def start (A : LocalInput I L n2) (Y : Space K n A.s) : Cursor K n A.s :=
  ⟨0,∅,∅,∅,by simp,by simp,layers A Y,.live⟩

def move (v : Cursor K n s) (i : Fin n) (z : Bool) : Cursor K n s :=
  ⟨v.clock+1,insert i v.R,if z then insert i v.hits else v.hits,∅,by simp,
    by split
       · exact insert_subset (mem_insert_self _ _) (v.subset.trans (subset_insert _ _))
       · exact v.subset.trans (subset_insert _ _),
    fun j => piece (v.pieces j) i z,.read⟩

def Regular (A : LocalInput I L n2) (R : Flags n) (v : Cursor K n A.s) :=
  v.R = R ∧ v.hits.card ≤ A.s ∧ CommonSlices A v

theorem initial (A : LocalInput I L n2) (Y : Space K n A.s) : Regular A ∅ (start A Y) := by
  refine ⟨rfl,by simp [start],fun j => ⟨?_,?_⟩⟩
  · intro y _ S _
    simp [start]
  intro x hx _ y hy
  change y ∈ layers A Y j at hy
  change _ ∈ layers A Y (j+1)
  rw [layers]
  exact apply_mem_map₂ _ hx hy

theorem Regular.next (h : Regular A R v) (laws : P2SliceInterface A)
    (lo : 0 < v.occupation) (i : Fin n) (hi : i ∉ R) (z : Bool) :
    Regular A (insert i R) (move v i z) := by
  have hh : i ∉ v.hits := fun a => hi (h.1 ▸ v.subset a)
  refine ⟨by simp [move,h.1],?_,fun j =>
    ⟨supportPiece (h.2.2 j).1 i z,multiplyPiece laws (h.2.2 j).2 i z⟩⟩
  unfold Cursor.occupation at lo
  cases z <;> simp [move,card_insert_of_notMem hh] <;> omega

omit [CharZero K] in
theorem moveLevel (v : Cursor K n s) (i : Fin n) (hi : i ∉ v.R)
    (h : 0 < v.occupation) (j : ℕ) :
    (move v i true).level j = v.present i j ∧ (move v i false).level j = v.absent i j := by
  have hh : i ∉ v.hits := fun a => hi (v.subset a)
  unfold Cursor.level Cursor.present Cursor.absent Cursor.m Cursor.occupation move
  simp only [ite_true, Bool.false_eq_true, ite_false,card_insert_of_notMem hh,card_insert_of_notMem hi]
  unfold Cursor.occupation at h
  rw [show s-(v.hits.card+1)+j=s-v.hits.card+j-1 by omega]
  exact ⟨rfl,rfl⟩

def horizon (n : ℕ) := ⌈2*power n 19 20⌉₊
def beginAt (n : ℕ) := ⌈power n 19 20⌉₊

theorem bound (p : PrefixScale n b c) :
    horizon n ≤ prefixLimit n ∧ prefixLimit n+halfSample n c ≤ ⌊c*n⌋₊ ∧
    ⌊c*n⌋₊ ≤ n ∧ 1 < halfSample n c := by
  have h : 0 ≤ power n 19 20 := by unfold power;positivity
  have a := Nat.ceil_lt_add_one (show 0 ≤ 2*power n 19 20 by positivity)
  have hc : 0 < c ∧ c ≤ 1 := by
    rcases p.fixed.2 with i|i <;> constructor <;> linarith [samHalfRange.1,samHalfRange.2]
  have g := Nat.floor_le (show 0 ≤ c*n by have := hc.1;positivity)
  exact ⟨(Nat.le_floor_iff (by positivity)).mpr (a.le.trans p.depth.2),p.sample.2,
    by exact_mod_cast g.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hc.2),p.sample.1⟩

theorem Regular.range (a : Regular A R v) (p : PrefixScale n b c) (h : R.card ≤ horizon n) :
    b+2 ≤ v.occupation ∧ v.occupation+b+2 ≤ v.m ∧ ∀ j ∈ Icc v.occupation (v.occupation+b),
      0 < adjacentSize v.m j ∧ adjacentSize v.m j + 1 ≤ halfSample n c := by
  exact p.adjacent v.m v.occupation ⟨v.R.card,A.s,v.hits.card,by rw [a.1];exact h.trans (bound p).1,
    A.valid.2,card_le_card v.subset,v.remaining,Nat.sub_add_cancel a.2.1⟩

