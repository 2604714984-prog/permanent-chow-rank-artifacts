module

public import PermExit1P3.Adapters
public import PermExit1P3.Eventual

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real

theorem roomForHalf {n s : ℕ} (h : Tall n) (hs : Window n s) : 2 ≤ n.choose s := by
  have k := h.width.2.1
  have u : 4*(n:ℝ)^(3/4:ℝ) ≤ radius n := Nat.le_ceil _
  have hn := h.large
  have a : (20:ℝ)*radius n ≤ n := by exact_mod_cast (by omega : 20*radius n ≤ n)
  have b : (1000000000000:ℝ) ≤ n := by exact_mod_cast hn
  have l : 1 ≤ s := by
    exact_mod_cast (show (1:ℝ) ≤ s by linarith [(abs_le.mp hs.2).1])
  have m := hs.1
  have base : 2 ≤ n.choose 1 := by rw [Nat.choose_one_right]; omega
  rcases le_or_gt s (n/2) with small|large
  · have c := lowerLayer l small
    unfold layer at c
    exact base.trans (by exact_mod_cast c)
  · have c := lowerLayer (by omega : 1 ≤ n-s) (by omega : n-s ≤ n/2)
    unfold layer at c
    rw [Nat.choose_symm (by omega : s ≤ n)] at c
    exact base.trans (by exact_mod_cast c)

theorem planAtOrder (U : P3UpstreamInterface) (n : ℕ) (h : LocalNumeric (chosenPlan U) n) :
    let q := U.schedule
    let l := (chosenPlan U).base.trans h.large
    let t := q.tree n l
    t.long = (scale2 U.fixed (U.finish.L+3) (by omega)).val ∧
    t.rates = raiseRate U.finish ∧
    U.returns.verified n t (U.returns.selection n) (U.returns.residual n) ∧
    (activeCoarse U n h).C_big = (U.fixed.caps 3).big ∧
    |(chosenPlan U).remainder n| < U.finish.base.c₀/6 ∧
    1/U.finish.base.c₀ < n := by
  have same := U.schedule.same n ((chosenPlan U).base.trans h.large)
  exact ⟨same.1,same.2.1,(chosenPlan U).valid n h.large _,coarseBinding U n h,h.margin,h.room⟩

theorem commonThreshold (U : P3UpstreamInterface) :
    ∃ N ≥ 3, ∀ n ≥ N, NumericM U n ∧
      TailCoeff n (center n) < 1/2 ∧ TailCoeff n (n.choose (markedEnd n)) < 1/4 ∧
      ∀ s, Window n s → 2 ≤ n.choose s := by
  obtain ⟨N,hN,a⟩ := eventuallyM U
  refine ⟨max N 1000000000000,hN.trans (le_max_left ..),?_⟩
  intro n hn
  obtain ⟨x,y⟩ := max_le_iff.mp hn
  have num := a n x
  have c := strictC11 n (by omega)
  exact ⟨num,c.1,c.2,fun _ => roomForHalf ⟨y,sampleLog num.2.1⟩⟩

end PermExit1P3
