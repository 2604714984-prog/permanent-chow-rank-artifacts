module

public import PermExit1P2.LexTerminal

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

theorem Valid.drift (h : Valid X R v) (m : matchesRank L X) (law : Neighbor X s)
    (p : Room n s a) (ht : R.card+d ≤ depth n a) (hd : 0 < d)
    (i : Fin n) (hi : i ∉ R) :
    branch i (gap 1) v ≤ v.gap 1 + (22/n)*charge L a d v i - (1/(n:ℝ))*stake v i := by
  obtain ⟨half,lo,up,_⟩ := h.room p (by omega)
  have hv : i ∉ v.R := by rw [h.read];exact hi
  obtain ⟨q,f,g⟩ := h.signs m law p ht hd i hi
  have e : branch i (gap 1) v = v.gap 1-v.delta i 1/v.m := by
    dsimp only [branch,gap,Cursor.fraction,Cursor.gap]
    rw [(moveLevel v i hv lo 1).1,(moveLevel v i hv lo 1).2,(moveLevel v i hv lo 0).1,
      (moveLevel v i hv lo 0).2,← v.weighted i 1 lo up,← v.weighted i 0 lo (by omega)]
    simpa only [localGap,Nat.cast_zero,Nat.cast_one,add_zero,one_mul,
      Cursor.absent,Cursor.present,Cursor.delta] using
      readIdentity v.m v.occupation 1 (v.present i 0) (v.absent i 0) (v.present i 1) (v.absent i 1) 0
  have y := readDrift p.numbers.1 (zero_le_one : (0:ℝ) ≤ 1) half
    (by exact_mod_cast Nat.sub_le n v.R.card) q f g rfl
  rw [e]
  unfold stake
  simp only [div_eq_mul_inv] at y ⊢
  linarith only [y]

theorem zeroAverage (L : Parent K n) (p : Room n s a) (h : R.card+d ≤ depth n a) :
    avg Rᶜ (zeroFlag L R) ≤ reserve L a d R := by
  classical
  have k := (reservePin L p h (q:=1) (by decide) p.numbers.2.2.2.2.2.2.1).2.2
  unfold avg zeroFlag
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
    (show zeroSites L R ⊆ Rᶜ from filter_subset _ _),sum_const,nsmul_eq_mul,mul_one]
  exact k

theorem Valid.meanCharge (h : Valid X R v) (L : Parent K n)
    (p : Room n s a) (ht : R.card+d ≤ depth n a) :
    totalCharge L a d v ≤ gap 1 v+7*reserve L a d R := by
  unfold totalCharge siteMean charge
  rw [h.read,avgAdd,avgConst (reserveBound p ht).1]
  unfold gap
  linarith [zeroAverage L p ht]

theorem Valid.meanDrift (h : Valid X R v) (m : matchesRank L X) (law : Neighbor X s)
    (p : Room n s a) (ht : R.card+d ≤ depth n a) (hd : 0 < d) :
    avg Rᶜ (fun i => branch i (gap 1) v) ≤
      gap 1 v + (22/n)*(gap 1 v+7*reserve L a d R) - (1/(n:ℝ))*siteMean stake v := by
  have g := avgMono Rᶜ (f:=fun i => branch i (gap 1) v)
    (g:=fun i => v.gap 1+(22/n)*charge L a d v i-(1/(n:ℝ))*stake v i)
    (fun i hi => h.drift m law p ht hd i (mem_compl.mp hi))
  rw [avgSub,avgAdd,avgScale,avgScale,avgConst (reserveBound p ht).1,← h.read] at g
  conv_lhs at g => rw [h.read]
  exact g.trans (sub_le_sub (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.meanCharge L p ht) (by positivity))) le_rfl)

