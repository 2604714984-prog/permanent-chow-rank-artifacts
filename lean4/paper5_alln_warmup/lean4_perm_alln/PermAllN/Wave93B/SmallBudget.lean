module
public import PermAllN.Wave93B.Accounts

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Sparse
open Clifford
set_option maxHeartbeats 4000000

theorem small10 {v c u r : ℕ → ℚ} (h : Accounts 10 v c u r) :
    targetCost 10 4 + bonus 10 ≤ earn v u r 4 + earn v u r 6 := by
  have e := h.zero
  have := h.mass 0
  have := h.mass 1
  have := h.mass 2
  have := h.mass 3
  have := h.mass 4
  have := h.mass 5
  have := h.mass 6
  have := h.hi 1 (by decide)
  have := h.both 2 (by decide)
  have := h.simple 3
  have := h.both 3 (by decide)
  have := h.cap 4 (by decide)
  have := h.rise 3 (by decide)
  have := h.hi 4 (by decide)
  have := h.lo 4 (by decide)
  have := h.both 5 (by decide)
  have := h.jump 4 (by decide)
  have := h.unn 0
  have := h.unn 1
  have := h.unn 2
  have := h.rnn 3
  norm_num [earn,seq,Finset.sum_range_succ,targetCost,bonus,C,Nat.choose,Nat.factorial] at *
  linarith

theorem small11 {v c u r : ℕ → ℚ} (h : Accounts 11 v c u r) :
    targetCost 11 5 + bonus 11 ≤ earn v u r 5 + earn v u r 6 := by
  have e := h.zero
  have := h.mass 0
  have := h.mass 1
  have := h.mass 2
  have := h.mass 3
  have := h.mass 4
  have := h.mass 5
  have := h.mass 6
  have := h.hi 1 (by decide)
  have := h.both 2 (by decide)
  have := h.simple 3
  have := h.both 3 (by decide)
  have := h.cap 4 (by decide)
  have := h.both 4 (by decide)
  have := h.cap 5 (by decide)
  have := h.rise 4 (by decide)
  have := h.jump 3 (by decide)
  have := h.both 5 (by decide)
  have := h.jump 4 (by decide)
  have := h.hi 6 (by decide)
  have := h.unn 0
  have := h.unn 1
  have := h.unn 2
  have := h.cnn 6
  have := h.rnn 3
  norm_num [earn,seq,Finset.sum_range_succ,targetCost,bonus,C,Nat.choose,Nat.factorial] at *
  linarith

theorem small12 {v c u r : ℕ → ℚ} (h : Accounts 12 v c u r) :
    targetCost 12 5 + bonus 12 ≤ earn v u r 5 + earn v u r 7 := by
  have e := h.zero
  have := h.mass 0
  have := h.mass 1
  have := h.mass 2
  have := h.mass 3
  have := h.mass 4
  have := h.mass 5
  have := h.mass 6
  have := h.mass 7
  have := h.hi 1 (by decide)
  have := h.both 2 (by decide)
  have := h.simple 3
  have := h.both 3 (by decide)
  have := h.cap 4 (by decide)
  have := h.both 4 (by decide)
  have := h.cap 5 (by decide)
  have := h.rise 4 (by decide)
  have := h.jump 3 (by decide)
  have := h.both 5 (by decide)
  have := h.lo 5 (by decide)
  have := h.both 6 (by decide)
  have := h.jump 5 (by decide)
  have := h.unn 0
  have := h.unn 1
  have := h.unn 2
  have := h.rnn 3
  norm_num [earn,seq,Finset.sum_range_succ,targetCost,bonus,C,Nat.choose,Nat.factorial] at *
  linarith

theorem small13 {v c u r : ℕ → ℚ} (h : Accounts 13 v c u r) :
    targetCost 13 6 + bonus 13 ≤ earn v u r 6 + earn v u r 7 := by
  have e := h.zero
  have := h.mass 0
  have := h.mass 1
  have := h.mass 2
  have := h.mass 3
  have := h.mass 4
  have := h.mass 5
  have := h.mass 6
  have := h.mass 7
  have := h.hi 1 (by decide)
  have := h.both 2 (by decide)
  have := h.simple 3
  have := h.both 3 (by decide)
  have := h.cap 4 (by decide)
  have := h.both 4 (by decide)
  have := h.cap 5 (by decide)
  have := h.jump 3 (by decide)
  have := h.both 5 (by decide)
  have := h.cap 6 (by decide)
  have := h.jump 4 (by decide)
  have := h.both 6 (by decide)
  have := h.cap 7 (by decide)
  have := h.rise 6 (by decide)
  have := h.jump 5 (by decide)
  have := h.hi 7 (by decide)
  have := h.unn 0
  have := h.unn 1
  have := h.unn 2
  have := h.rnn 3
  norm_num [earn,seq,Finset.sum_range_succ,targetCost,bonus,C,Nat.choose,Nat.factorial] at *
  linarith

theorem small14 {v c u r : ℕ → ℚ} (h : Accounts 14 v c u r) :
    targetCost 14 6 + bonus 14 ≤ earn v u r 6 + earn v u r 8 := by
  have e := h.zero
  have := h.mass 0
  have := h.mass 1
  have := h.mass 2
  have := h.mass 3
  have := h.mass 4
  have := h.mass 5
  have := h.mass 6
  have := h.mass 7
  have := h.mass 8
  have := h.hi 1 (by decide)
  have := h.both 2 (by decide)
  have := h.simple 3
  have := h.both 3 (by decide)
  have := h.cap 4 (by decide)
  have := h.both 4 (by decide)
  have := h.cap 5 (by decide)
  have := h.jump 3 (by decide)
  have := h.both 5 (by decide)
  have := h.cap 6 (by decide)
  have := h.rise 5 (by decide)
  have := h.jump 4 (by decide)
  have := h.hi 6 (by decide)
  have := h.lo 6 (by decide)
  have := h.both 7 (by decide)
  have := h.jump 6 (by decide)
  have := h.unn 0
  have := h.unn 1
  have := h.unn 2
  have := h.rnn 3
  norm_num [earn,seq,Finset.sum_range_succ,targetCost,bonus,C,Nat.choose,Nat.factorial] at *
  linarith

theorem small15 {v c u r : ℕ → ℚ} (h : Accounts 15 v c u r) :
    targetCost 15 7 + bonus 15 ≤ earn v u r 7 + earn v u r 8 := by
  have e := h.zero
  have := h.mass 0
  have := h.mass 1
  have := h.mass 2
  have := h.mass 3
  have := h.mass 4
  have := h.mass 5
  have := h.mass 6
  have := h.mass 7
  have := h.mass 8
  have := h.hi 1 (by decide)
  have := h.hi 2 (by decide)
  have := h.simple 3
  have := h.both 3 (by decide)
  have := h.cap 4 (by decide)
  have := h.both 4 (by decide)
  have := h.cap 5 (by decide)
  have := h.jump 3 (by decide)
  have := h.both 5 (by decide)
  have := h.cap 6 (by decide)
  have := h.jump 4 (by decide)
  have := h.both 6 (by decide)
  have := h.cap 7 (by decide)
  have := h.rise 6 (by decide)
  have := h.jump 5 (by decide)
  have := h.both 7 (by decide)
  have := h.jump 6 (by decide)
  have := h.hi 8 (by decide)
  have := h.unn 0
  have := h.unn 1
  have := h.unn 2
  have := h.cnn 8
  have := h.rnn 3
  norm_num [earn,seq,Finset.sum_range_succ,targetCost,bonus,C,Nat.choose,Nat.factorial] at *
  linarith


end Sparse

end PermAllN.Wave93B
