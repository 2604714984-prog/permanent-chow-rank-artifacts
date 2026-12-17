module

public import PermExit1P2.PrefixPathCost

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

def depths (n : ℕ) := Ico (beginAt n) (horizon n)

theorem depthSize (p : PrefixScale n b c) :
    (depths n).Nonempty ∧ power n 19 20 ≤ 2*(depths n).card := by
  have h : 0 ≤ power n 19 20 := by unfold power;positivity
  have a : 2*power n 19 20 ≤ (horizon n:ℝ) := Nat.le_ceil _
  have f : (beginAt n:ℝ) < 2*power n 19 20 := p.depth.1
  have e : beginAt n < horizon n := by exact_mod_cast f.trans_le a
  have z : (depths n).Nonempty := ⟨beginAt n,mem_Ico.mpr ⟨le_rfl,e⟩⟩
  have m : (depths n).card+beginAt n = horizon n := by
    rw [depths,Nat.card_Ico,Nat.sub_add_cancel e.le]
  have k : ((depths n).card:ℝ)+beginAt n = horizon n := by exact_mod_cast m
  have u : (1:ℝ) ≤ (depths n).card := by exact_mod_cast card_pos.mpr z
  have g : (beginAt n:ℝ) < power n 19 20+1 := Nat.ceil_lt_add_one h
  exact ⟨z,by linarith⟩

theorem firstPos (p : PrefixScale n b c) (laws : P2SliceInterface A) (Y : Space K n A.s) :
    0 ≤ pot A Y b c 0 := by
  obtain ⟨a,d,e⟩ := prices p laws Y (Nat.zero_le _)
  exact a.trans (d.trans e)

theorem depthChoice (p : PrefixScale n b c) (w : prefixRoom n b c) (laws : P2SliceInterface A)
    (Y : Space K n A.s) (hd : 22*b ≤ p.drift) :
    ∃ t ∈ depths n, mean A Y t (bill L b c) ≤ 6*power n 1 20*pot A Y b c 0 := by
  obtain ⟨a,h⟩ := depthSize p
  let P := pot A Y b c 0
  have d : 0 ≤ P := firstPos p laws Y
  have pn : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have z : 1 ≤ power n 1 20 := Real.one_le_rpow pn (by norm_num)
  have e : power n 19 20*power n 1 20 = n := by
    rw [power,power,← Real.rpow_add (by linarith : (0:ℝ)<n)]
    norm_num
  have g : (n:ℝ) ≤ 2*(depths n).card*power n 1 20 :=
    e.symm.trans_le (mul_le_mul_of_nonneg_right h (by linarith))
  have m := (estimates p w laws Y hd).2
  have i : depths n ⊆ Finset.range (horizon n) := fun _ ht => mem_range.mpr (mem_Ico.mp ht).2
  have y := sum_le_sum_of_subset_of_nonneg i
    (fun k hk _ => payPos p laws Y (mem_range.mp hk).le)
  have hb : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by have := p.fixed.1;omega)
  have f : ∑ k ∈ depths n, pay A Y k ≤ ∑ _k ∈ depths n, 4*power n 1 20*P := by
    rw [sum_const,nsmul_eq_mul]
    apply (y.trans m).trans
    apply (div_le_self (by change 0 ≤ 2*n*P;positivity) hb).trans
    change 2*n*P ≤ _
    linarith only [mul_le_mul_of_nonneg_right g d]
  obtain ⟨k,hk,r⟩ := exists_le_of_sum_le a f
  have l := (estimates p w laws Y hd).1 k (mem_Ico.mp hk).2.le
  refine ⟨k,hk,?_⟩
  unfold bill
  rw [meanAdd]
  change pay A Y k + _ ≤ 6*power n 1 20*P
  have k₁ : mean A Y k (fees L b c) ≤ 2*P := l.2.2
  linarith only [r,k₁,mul_le_mul_of_nonneg_right z d]

