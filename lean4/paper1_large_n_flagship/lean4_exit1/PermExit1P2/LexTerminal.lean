module

public import PermExit1P2.LexIncidence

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

def words (v : Cursor K n s) : ℝ := v.m.choose v.occupation

def amount (r : History n) (v : Cursor K n s) :=
  (∑ i ∈ v.Rᶜ, misses r (v.pieces 0) (v.pieces 1) i) / words v

def totalCharge (L : Parent K n) (a : ℝ) (d : ℕ) (v : Cursor K n s) :=
  siteMean (charge L a d) v

theorem Valid.wordBounds (h : Valid X R v) (p : Room n s a) (ht : R.card ≤ depth n a) :
    0 < words v ∧ dim (v.pieces 0) ≤ words v := by
  have up := (h.room p ht).2.2.1
  refine ⟨?_,supportCap h.bottom⟩
  unfold Lex.words
  exact_mod_cast Nat.choose_pos (by omega : v.occupation ≤ v.m)

theorem Valid.localSum (h : Valid X R v) (m : matchesRank L X) (p : Room n s a)
    (ht : R.card ≤ depth n a) (e : v.R ∪ r.toFinset=univ) :
    (∑ i ∈ v.Rᶜ, misses r (v.pieces 0) (v.pieces 1) i) ≤
      ∑ i ∈ v.Rᶜ, (bias v 0 i+bias v 1 i+zeroFlag L v.R i*words v) := by
  classical
  have up := (h.room p ht).2.2.1
  have g : 0 < v.m := by omega
  rw [sum_add_distrib,sum_add_distrib,← extras h.bottom h.hits g e,← extras h.top h.hits g e,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases z : L i ∈ slotSpan L v.R
  · have d : i ∈ zeroSites L v.R := mem_filter.mpr ⟨hi,z⟩
    rw [zeroFlag,ite_eq_left d,one_mul]
    exact ((missCap i h.bottom e _).trans (h.wordBounds p ht).2).trans
      (le_add_of_nonneg_left (add_nonneg (extraPos h.bottom e i) (extraPos h.top e i)))
  apply (active (h.multiply.extendsWord m z) h.bottom h.top e).trans
  exact le_add_of_nonneg_right (mul_nonneg (by unfold zeroFlag;split <;> norm_num) (h.wordBounds p ht).1.le)

theorem Valid.terminal (h : Valid X R v) (m : matchesRank L X) (law : Neighbor X s)
    (p : Room n s a) (ht : R.card+d ≤ depth n a) (hd : 0 < d)
    (e : v.R ∪ r.toFinset=univ) :
    amount r v ≤ n*(4*siteMean stake v+25*totalCharge L a d v) := by
  have y : R.card ≤ depth n a := by omega
  obtain ⟨_,lo,up,_⟩ := h.room p y
  have cw := (h.wordBounds p y).1
  let F := fun i => 4*stake v i+25*charge L a d v i
  have k : ∀ i ∈ v.Rᶜ, bias v 0 i+bias v 1 i+zeroFlag L v.R i*words v ≤ F i*words v := by
    intro i hi
    obtain ⟨z,_,u⟩ := h.signs m law p ht hd i (by rw [← h.read];exact mem_compl.mp hi)
    have t : 0 ≤ stake v i := le_max_right _ _
    have r : v.delta i 0 ≤ stake v i := le_max_left _ _
    have r' : v.delta i 1 ≤ stake v i+8*charge L a d v i := by linarith [(abs_le.mp u).2]
    have g : zeroFlag L v.R i ≤ charge L a d v i := by
      rw [charge,h.read]
      linarith [h.low m law p ht,reservePos L a d R]
    have j := (biasCap v 1 lo up i (by positivity) r').trans
      (mul_le_mul_of_nonneg_right (nextCap h p y) (by positivity))
    have w := biasCap v 0 lo (by omega) i t r
    rw [Nat.add_zero] at w
    unfold F
    unfold Lex.words at *
    linarith only [j,w,mul_le_mul_of_nonneg_right g cw.le]
  rw [amount,div_le_iff₀ cw]
  apply ((h.localSum m p y e).trans (sum_le_sum k)).trans
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ cw.le
  have nn : 0 ≤ avg v.Rᶜ F := by
    apply avgNonneg
    intro i hi
    have u := (h.signs m law p ht hd i (by rw [← h.read];exact mem_compl.mp hi)).1
    have g : 0 ≤ stake v i := le_max_right _ _
    unfold F
    positivity
  have d₁ : (v.Rᶜ.card:ℝ) ≤ n := by exact_mod_cast (by simpa using card_le_univ v.Rᶜ : v.Rᶜ.card ≤ n)
  have t₁ : 0 < v.Rᶜ.card := card_pos.mpr (reserveBound p (R:=v.R) (d:=d) (by rw [h.read];exact ht)).1
  have l := mul_le_mul_of_nonneg_right d₁ nn
  conv_lhs at l => rw [avg,mul_div_cancel₀ _ (by positivity)]
  conv_rhs at l => rw [show avg v.Rᶜ F = 4*siteMean stake v+25*totalCharge L a d v by
    unfold F;rw [avgAdd,avgScale,avgScale];rfl]
  exact l

