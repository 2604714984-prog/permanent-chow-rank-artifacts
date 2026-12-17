module

public import PermExit1P2.LexSlice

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

def charge (L : Parent K n) (a : ℝ) (d : ℕ) (v : Cursor K n s) (i : Fin n) :=
  v.gap 1+6*reserve L a d v.R+zeroFlag L v.R i

theorem Valid.room (h : Valid X R v) (p : Room n s a) (ht : R.card ≤ depth n a) :
    (n:ℝ)/2 ≤ v.m ∧ 0 < v.occupation ∧ v.occupation+1 < v.m ∧
    (v.m:ℝ)/3 ≤ v.occupation ∧ (v.m:ℝ)/3 ≤ (v.m:ℝ)-v.occupation-1 ∧
    0 < adjacentSize v.m v.occupation ∧ adjacentSize v.m v.occupation+1 ≤ batch n a :=
  p.window v (h.read.symm ▸ ht) h.hits

theorem Valid.low (h : Valid X R v) (m : matchesRank L X) (law : Neighbor X s)
    (p : Room n s a) (ht : R.card+d ≤ depth n a) :
    0 ≤ v.gap 1+reserve L a d R := by
  obtain ⟨_,_,u,_,_,g,e⟩ := h.room p (by omega)
  have z := (reservePin L p ht g e).1
  unfold Cursor.gap
  linarith only [h.loss m law (by omega),z]

theorem Valid.childLoss (h : Valid X R v) (m : matchesRank L X) (law : Neighbor X s)
    (p : Room n s a) (ht : R.card+d ≤ depth n a) (hd : 0 < d)
    (i : Fin n) (hi : i ∉ R) (z : Bool) :
    0 ≤ (move v i z).level 1-(move v i z).level 0+reserve L a d R := by
  have lo := (h.room p (by omega)).2.1
  have o := h.next lo i hi z
  obtain ⟨_,_,u,_,_,g,e⟩ := o.room p (by rw [card_insert_of_notMem hi];omega)
  have y := (reservePin L p ht g e).2.1 i hi
  linarith only [o.loss m law (by omega),y]

theorem Valid.delta (h : Valid X R v) (p : Room n s a) (ht : R.card+d ≤ depth n a)
    (hd : 0 < d) (i : Fin n) (hi : i ∉ R) (j : ℕ) (hj : j ≤ 1) :
    -1 ≤ v.delta i j ∧ v.delta i j ≤ 1 := by
  have lo := (h.room p (by omega)).2.1
  have a : ∀ z, (move v i z).level j ∈ Set.Icc (0:ℝ) 1 := by
    intro z
    have g := h.next lo i hi z
    exact g.cap (g.room p (by rw [card_insert_of_notMem hi];omega)).2.2.1 hj
  have f := a true
  have g := a false
  obtain ⟨l,k⟩ := moveLevel v i (show i ∉ v.R by rw [h.read];exact hi) lo j
  rw [l,Set.mem_Icc] at f
  rw [k,Set.mem_Icc] at g
  change -1 ≤ v.present i j-v.absent i j ∧ v.present i j-v.absent i j ≤ 1
  constructor <;> linarith

theorem Valid.signs (h : Valid X R v) (m : matchesRank L X) (law : Neighbor X s)
    (p : Room n s a) (ht : R.card+d ≤ depth n a) (hd : 0 < d)
    (i : Fin n) (hi : i ∉ R) :
    0 ≤ charge L a d v i ∧ max (-v.delta i 0) 0 ≤ 3*charge L a d v i ∧
    |v.delta i 1-v.delta i 0| ≤ 8*charge L a d v i := by
  classical
  obtain ⟨_,lo,up,f,g,_⟩ := h.room p (by omega)
  have hv : i ∉ v.R := by rw [h.read];exact hi
  have u := reservePos L a d R
  by_cases z : L i ∈ slotSpan L R
  · have e : 1 ≤ charge L a d v i := by
      have e : i ∈ zeroSites L R := mem_filter.mpr ⟨mem_compl.mpr hi,z⟩
      rw [charge,h.read,zeroFlag,ite_eq_left e]
      linarith [h.low m law p ht]
    have y := h.delta p ht hd i hi 0 (by decide)
    have w := h.delta p ht hd i hi 1 le_rfl
    exact ⟨by linarith,max_le (by linarith) (by linarith),abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have hz : i ∉ zeroSites L R := fun q => z (mem_filter.mp q).2
  have k : ReadBand v.m v.occupation (reserve L a d R) 1 (v.present i) (v.absent i) := by
    refine ⟨by exact_mod_cast (show 0<v.m by omega),u,le_rfl,?_,?_,?_⟩
    · intro j hj
      rw [show j=0 by omega,Nat.cast_zero,add_zero,sub_zero]
      exact ⟨f,g⟩
    · intro j hj
      rw [show j=0 by omega,zero_add,← (moveLevel v i hv lo 0).1,← (moveLevel v i hv lo 0).2,
        ← (moveLevel v i hv lo 1).1,← (moveLevel v i hv lo 1).2]
      exact ⟨h.childLoss m law p ht hd i hi true,h.childLoss m law p ht hd i hi false⟩
    intro j hj
    rw [show j=0 by omega,zero_add]
    unfold Cursor.present Cursor.absent
    rw [Nat.add_sub_cancel]
    exact div_le_div_of_nonneg_right (h.multiply.extendsWord m (by rw [h.read];exact z)).dimBound
      (by positivity)
  have t := k.basic.2
  rw [v.weighted i 1 lo up,v.weighted i 0 lo (by omega)] at t
  rw [charge,h.read,zeroFlag,ite_eq_right hz,add_zero]
  rw [show 2*(↑(1:ℕ):ℝ)+4=6 by norm_num] at t
  exact t

