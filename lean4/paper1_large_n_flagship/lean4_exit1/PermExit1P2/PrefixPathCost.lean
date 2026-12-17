module

public import PermExit1P2.PrefixDrift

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

/-- 逆序存储已读位。每一项只用读取该位以前的回答律。 -/
def pathFee (A : LocalInput I L n2) (Y : Space K n A.s) (b : ℕ) (c : ℝ) :
    History n → ℝ
  | [] => 0
  | i::u => pathFee A Y b c u + answers A Y u (absGap b) +
      answers A Y u (fun v => fee L b c v i)

theorem pathPos (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (Y : Space K n A.s) (hr : r ∈ orders n t) (ht : t ≤ horizon n) :
    0 ≤ pathFee A Y b c r := by
  induction t generalizing r with
  | zero =>
    have e : r = [] := by simpa [orders] using hr
    rw [e,pathFee]
  | succ k ih =>
    obtain ⟨u,hu,o⟩ := mem_biUnion.mp hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp o
    have h : k ≤ horizon n := by omega
    rw [pathFee]
    exact add_nonneg (add_nonneg (ih hu h) (answerPos p laws hu h (fun v _ => abs_nonneg _)))
      (answerPos p laws hu h (fun v hv =>
        (hv.basics p laws (by rw [(ordered u hu).2.2.1];exact h) i).1))

theorem pathStep (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (Y : Space K n A.s) (ht : t ≤ horizon n) (hr : r ∈ orders n t) :
    avg (rest r) (fun i => pathFee A Y b c (i::r)) = pathFee A Y b c r +
      answers A Y r (absGap b) + answers A Y r (fees L b c) := by
  have d : r.toFinset.card ≤ horizon n := by rw [(ordered r hr).2.2.1];exact ht
  simp only [pathFee]
  rw [avgAdd,avgConst (show (rest r).Nonempty from cardRest p d),
    expectAvg _ (rest r) (fee L b c)]
  congr 1
  apply le_antisymm <;> apply answerMono p laws hr ht <;>
    intro v hv <;> simp only [fees,siteMean,hv.1,rest] <;> exact le_rfl

theorem pathCap (p : PrefixScale n b c) (w : prefixRoom n b c) (laws : P2SliceInterface A)
    (Y : Space K n A.s) (hd : 22*b ≤ p.drift) (ht : t ≤ horizon n) :
    avg (orders n t) (pathFee A Y b c) ≤ 4*t*pot A Y b c 0 := by
  induction t with
  | zero => simp [orders,avg,pathFee]
  | succ k ih =>
    have h : k ≤ horizon n := by omega
    have f := (estimates p w laws Y hd).1 k h
    rw [orderStep,avgEq _ (g:=fun r => pathFee A Y b c r +
      answers A Y r (absGap b) + answers A Y r (fees L b c)) (fun _ hr => pathStep p laws Y h hr),
      avgAdd,avgAdd,Nat.cast_succ]
    unfold mean at f
    linarith only [ih h,f.2.1,f.2.2]

theorem billPos (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (Y : Space K n A.s) (hr : r ∈ orders n t) (ht : t ≤ horizon n) :
    0 ≤ answers A Y r (bill L b c) := by
  refine answerPos p laws hr ht fun v hv => add_nonneg (avgNonneg _ (fun _ _ => le_max_right _ _))
    (avgNonneg _ (fun i _ => ?_))
  exact (hv.basics p laws (by rw [(ordered r hr).2.2.1];exact ht) i).1

