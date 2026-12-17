module

public import PermExit1P2.LexReserve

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

theorem liftable.dimBound (a : liftable i (piece Y i false) (piece Z i true)) :
    dim (piece Y i false) ≤ dim (piece Z i true) := by
  let r : History n := (univ : Flags n).toList
  have e : ∅ ∪ r.toFinset=univ := by simp [r]
  have g := transferSum (mark r (piece Z i true)) s i
  rw [← mass r (R:=∅) (P:=∅) (by intro _ _ _ _;simp) e,
    ← mass r (R:=∅) (P:=∅) (Y:=piece Z i true) (by intro _ _ _ _;simp) e]
  apply le_trans _ (g.trans_le (show _ ≤ Swap.volume _ _ from sum_le_sum fun T _ => by
    split
    · exact le_rfl
    · rcases binary r (piece Z i true) T with q|q <;> simp [q]))
  refine sum_le_sum fun S _ => ?_
  split
  · next h =>
    exact (markZero (fun l => by have := pieceBit l;simp [bit,h] at this)).le
  next h => exact lifted a h

def siteDefect (X : Space K n 1) (R : Flags n) (q : ℕ) :=
  fixedMean Rᶜ (fun S => (R ∪ S).card-dim (cols X (R ∪ S))) q -
  (R.card-dim (cols X R))

/-- 上游邻层乘法在原标号、已固定位置上的形式。 -/
def Neighbor (X : Space K n 1) (s : ℕ) : Prop :=
  ∀ R P : Flags n, P ⊆ R → ∀ j : ℕ, P.card+j=s → j < n-R.card →
  ∀ (Y : Space K n s) (Z : Space K n (s+1)), Supported R P Y → acts X R Y Z →
  let m := n-R.card
  let q := adjacentSize m j
  dim Y/m.choose j ≤ dim Z/m.choose (j+1)+siteDefect X R q/q

structure Valid (X : Space K n 1) (R : Flags n) (v : Cursor K n s) : Prop where
  read : v.R=R
  hits : v.hits.card ≤ s
  bottom : Supported v.R v.hits (v.pieces 0)
  top : Supported v.R v.hits (v.pieces 1)
  multiply : acts X v.R (v.pieces 0) (v.pieces 1)

def start (Y : Space K n s) (Z : Space K n (s+1)) : Cursor K n s :=
  ⟨0,∅,∅,∅,by simp,by simp,fun j => match j with
    | 0 => Y
    | 1 => Z
    | _+2 => ⊥,.live⟩

theorem rootValid (a : acts X ∅ Y Z) : Valid X ∅ (start Y Z) :=
  ⟨rfl,by simp [start],by intro _ _ _ _;simp [start],by intro _ _ _ _;simp [start],a⟩

theorem Valid.next (h : Valid X R v) (lo : 0 < v.occupation)
    (i : Fin n) (hi : i ∉ R) (z : Bool) :
    Valid X (insert i R) (move v i z) := by
  have hh : i ∉ v.hits := fun a => hi (h.read ▸ v.subset a)
  refine ⟨by simp [move,h.read],?_,supportPiece h.bottom i z,supportPiece h.top i z,
    h.multiply.next i z⟩
  unfold Cursor.occupation at lo
  cases z <;> simp [move,card_insert_of_notMem hh] <;> omega

theorem Valid.loss (h : Valid X R v) (m : matchesRank L X)
    (law : Neighbor X s) (up : v.occupation < v.m) :
    let q := adjacentSize v.m v.occupation
    v.level 0 ≤ v.level 1+defectMean L R q/q := by
  have y := law v.R v.hits v.subset v.occupation
    (by unfold Cursor.occupation;have := h.hits;omega) up _ _ h.bottom h.multiply
  have g : ∀ q, defectMean L R q = siteDefect X v.R q := by
    intro q
    unfold matchesRank at m
    rw [← h.read]
    simp only [defectMean,siteDefect,totalMean,nullity,m]
  dsimp only
  rw [g]
  exact y

theorem Valid.cap (h : Valid X R v) (up : v.occupation+1 < v.m) {j : ℕ} (hj : j ≤ 1) :
    v.level j ∈ Set.Icc (0:ℝ) 1 := by
  have g : Supported v.R v.hits (v.pieces j) := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact h.bottom
    exact h.top
  have q := supportCap g
  rw [show s+j-v.hits.card=v.occupation+j by unfold Cursor.occupation;have := h.hits;omega] at q
  have d := Nat.choose_pos (show v.occupation+j ≤ v.m by omega)
  exact ⟨by unfold Cursor.level dim;positivity,
    (div_le_one (by positivity : 0 < (v.m.choose (v.occupation+j):ℝ))).mpr q⟩

