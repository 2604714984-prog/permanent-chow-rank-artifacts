module

public import PermExit1.MergeRealization

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge.W
open PermExit1 F4_0 Finset Module LinearMap PermExit1P3
open scoped Classical
universe u v
open Book F4_W

def ends {n : ℕ} (p5 : 5 ≤ primary n) : Ends n :=
  ⟨n/2,endW n true,primary n,n/2+2,rfl,by simp [endW];omega,
    by simp [primary,endW] at *;omega,by simp [primary,endW] at *;omega,by omega,
    by simp [endW],by omega,by simp [primary,endW];omega⟩

variable {K : Type u} [Field K] [CharZero K] {n j : ℕ} {ι : Type v} [Fintype ι]
  (L : ι → Parent K n) (h : 2 ≤ n)


theorem castArm (f : ℕ → ℚ) (l : ℕ) :
    (sumArm f l:ℝ) = ∑ j ∈ sources l, (f j:ℝ) := by
  induction l using Nat.twoStepInduction with
  | zero => simp [sumArm,sources]
  | one => simp [sumArm,show sources 1 = ∅ by decide]
  | more l ih _ =>
    rw [sumArm,Rat.cast_add,ih,sourcesStep,sum_insert (by simp [sources]),add_comm]

theorem castRead (l : ℕ) (hl : l ≤ n) :
    (sumArm (F4_W.density L h univ) l:ℝ) =
      ∑ j ∈ sources l, (ledger L h univ).c univ j / layer n j := by
  rw [castArm]
  apply sum_congr rfl
  intro j hj
  have hn : j ≤ n := ((Finset.mem_range.mp (mem_filter.mp hj).1).le.trans hl)
  rw [cost L h _ hn,F4_W.density,dite_eq_left hn,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,layer]

theorem xiReal (p5 : 5 ≤ primary n) :
    (F4_W.Xi L h (ends p5) univ:ℝ) = (ledger L h univ).Xi univ := by
  let r := n/2
  let t := endW n true
  have hr : r ≤ n := Nat.div_le_self n 2
  have ht : t ≤ n := by simp [t,endW]
  have same : n.choose t = n.choose r := Nat.choose_symm hr
  have a : (F4_W.height L (ends p5) univ:ℝ) = (ledger L h univ).T univ := by
    simp only [F4_W.height,Rat.cast_sum,Rat.cast_sub,Rat.cast_natCast]
    rfl
  rw [F4_W.Xi,Rat.cast_sub,Rat.cast_add,castRead L h (ends p5).r hr,castRead L h (ends p5).h ht,
    Rat.cast_add,Rat.cast_add,Rat.cast_div,a]
  simp only [F4_W.endCost,Rat.cast_div,Rat.cast_natCast]
  unfold Book.Xi
  rw [priced L h _ hr,priced L h _ ht]
  change _ - ((kRank L h univ r hr:ℝ) / n.choose r +
      (kRank L h univ t ht:ℝ) / n.choose t + (ledger L h univ).T univ / n.choose r) = _
  rw [same,← add_div,← add_div]
  rfl

theorem slackReal (p5 : 5 ≤ primary n) :
    (slack L h (ends p5) univ:ℝ) = (ledger L h univ).sigma := by
  simp only [slack,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_sum,Rat.cast_pow,Rat.cast_natCast]
  unfold Book.sigma
  rw [zVal L h _ (Nat.div_le_self n 2),zVal L h _ (show endW n true ≤ n by simp [endW])]
  rfl

theorem acct (p5 : 5 ≤ primary n)
    (xi : (ledger L h univ).Xi univ = (ledger L h univ).sigma)
    (pos : 0 ≤ (ledger L h univ).sigma)
    (mass : both n (layer n) + d n = (PermExit1P3.G n:ℝ)) :
    F4_W.Xi L h (ends p5) univ = slack L h (ends p5) univ ∧
    0 ≤ slack L h (ends p5) univ ∧
    sumArm (fun j => n.choose j) (ends p5).r + sumArm (fun j => n.choose j) (ends p5).h +
      n.choose (ends p5).r = (PermExit1.G n:ℚ) := by
  refine ⟨Rat.cast_injective (α:=ℝ) ?_, (Rat.cast_le (K:=ℝ)).mp ?_, Rat.cast_injective (α:=ℝ) ?_⟩
  · rw [xiReal,slackReal,xi]
  · rw [Rat.cast_zero,slackReal];exact pos
  · simp only [Rat.cast_add,castArm,Rat.cast_natCast]
    exact mass

end Perm86.Merge.W
