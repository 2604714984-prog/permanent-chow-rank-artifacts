module

public import PermExit1P2.LexDrift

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

theorem pinned (p : Room n s a) (L : Parent K n) (ht : R.card+d ≤ depth n a) :
    nullity L R ≤ n*reserve L a d R := by
  let q := batch n a+d
  have y : nullity L R ≤ totalMean L R q := by
    exact (fixedUnit Rᶜ q (reserveBound p ht).2.1 (nullity L R)).ge.trans
      (fixedOrder _ _ (fun _ _ => nullityMono L subset_union_left))
  have hp := p.rate
  have hn := p.numbers.1
  have g : 1 ≤ n*costUnit n a := by
    rw [costUnit,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have e : a^2 ≤ 32 := by nlinarith [p.small]
    linarith only [mul_le_mul_of_nonneg_right e hn.le]
  rw [reserve,← mul_assoc]
  exact y.trans (le_mul_of_one_le_left (totalPos _ _ _) g)

theorem Valid.payFirst (h : Valid X R v) (m : matchesRank L X) (p : Room n s a)
    (ht : R.card ≤ depth n a) (hi : i ∉ R) (e : insert i R ∪ r.toFinset=univ) :
    misses (i::r) (v.pieces 0) (v.pieces 1) i ≤
      (nullity L (insert i R)-nullity L R)*words v := by
  by_cases z : L i ∈ slotSpan L R
  · have g : nullity L (insert i R)-nullity L R=1 := by
      rw [nullity,nullity,card_insert_of_notMem hi,spanInsert,
        sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr z),Nat.cast_add,Nat.cast_one]
      ring
    have u : v.R ∪ (i::r).toFinset=univ := by
      rw [h.read,List.toFinset_cons,union_insert,← insert_union,e]
    rw [g,one_mul]
    exact (missCap i h.bottom u _).trans (h.wordBounds p ht).2
  rw [first (h.multiply.extendsWord m (by rw [h.read];exact z)) r]
  exact mul_nonneg (sub_nonneg.mpr (nullityInsert L i R)) (h.wordBounds p ht).1.le

def bad (r : History n) (v : Cursor K n s) :=
  ∑ i ∈ v.Rᶜ, misses r (v.pieces 0) (v.pieces 1) i

theorem Valid.nextCost (h : Valid X R v) (p : Room n s a) (ht : R.card ≤ depth n a)
    (hi : i ∉ R) (r : History n) :
    branch i (amount r) v = (bad r (move v i true)+bad r (move v i false))/words v := by
  obtain ⟨_,lo,up,_⟩ := h.room p ht
  have f : i ∉ v.R := by rw [h.read];exact hi
  have hh : i ∉ v.hits := fun e => f (v.subset e)
  have a : words (move v i true) = (v.m-1).choose (v.occupation-1) := by
    unfold words Cursor.m Cursor.occupation move
    simp [card_insert_of_notMem hh,card_insert_of_notMem f,← Nat.sub_sub]
  have b : words (move v i false) = (v.m-1).choose v.occupation := by
    unfold words Cursor.m Cursor.occupation move
    simp [card_insert_of_notMem f,← Nat.sub_sub]
  unfold branch amount
  rw [a,b]
  exact splitWeight v.m v.occupation lo (by omega) _ _

theorem Valid.readCost (h : Valid X R v) (m : matchesRank L X) (p : Room n s a)
    (ht : R.card ≤ depth n a) (hi : i ∉ R) (e : insert i R ∪ r.toFinset=univ) :
    amount (i::r) v + nullity L R ≤ branch i (amount r) v+nullity L (insert i R) := by
  rw [h.nextCost p ht hi,← le_sub_iff_add_le,add_sub_assoc]
  have hv : i ∈ v.Rᶜ := by rw [h.read];exact mem_compl.mpr hi
  have g : (insert i v.R)ᶜ = v.Rᶜ.erase i := by ext;simp
  rw [amount,div_le_iff₀ (h.wordBounds p ht).1,add_mul,div_mul_cancel₀ _ (h.wordBounds p ht).1.ne',
    ← add_sum_erase _ _ hv,add_comm]
  exact add_le_add (by
    dsimp only [bad,move]
    rw [g,← sum_add_distrib]
    exact sum_le_sum fun j _ => missSplit r _ _ i j) (h.payFirst m p ht hi e)

