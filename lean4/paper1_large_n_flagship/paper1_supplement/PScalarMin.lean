import PScalarBandPair

/-! The two scalar endpoint bounds share the same central slack.
Paper 1 takes the smaller right hand side before (29) and (30). -/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1800
namespace Paper1.ScalarBand
open Finset PermExit1 PermExit1.F4_0 PermExit1P3
open Perm86.Merge.W PermExit1P3.Book PermExit1P3.Transport
open scoped Classical
universe u v
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v} [Fintype ι]
    (L : ι → Parent K n) (h : 2 ≤ n) (M : Finset ι) {w : ι → K}
    (ht : ∑ i ∈ M, w i • weightedTerm (L i) = (target K n).val)
    (nw : ∀ i ∈ M, w i ≠ 0)

include ht in
theorem fill (j : ℕ) (hj : j ≤ n) : (ledger L h M).c M j = (layer n j)^2 := by
  have zero : F4_0.loss L h M j hj = 0 := by
    rw [loss_zero]
    intro x hx
    rw [IP, mem_Ann, ← ht, map_sum]
    apply sum_eq_zero
    intro i hi
    rw [map_smul]
    exact (congrArg (w i • ·) ((mem_IF L M j hj x).mp hx i hi)).trans (smul_zero _)
  have a := (balanceRanks L h M j hj).2
  rw [zero,zero_add] at a
  rw [cost L h _ hj,a,layer,Nat.cast_pow]

include ht nw

theorem pairing : (ledger L h M).Pairing := by
  let b := ledger L h M
  have r := restrictPair L h M ht nw ∅ (empty_subset _)
  have empty : b.k ∅ (endW n true) = 0 := by
    rw [kOrd L h M _ _ (show endW n true ≤ n by simp [endW]),
      PermExit1P3C.kRank_empty,Nat.cast_zero]
  change b.z (M \ ∅) (n/2) + b.k M (endW n true) - b.k ∅ (endW n true) ≤
      (∑ i ∈ M,b.H i) - ∑ i ∈ ∅,b.H i at r
  rw [empty,sdiff_empty,sum_empty,sub_zero,sub_zero] at r
  have z : b.z M (endW n true) = b.k M (endW n true) + (d n)^2 := by
    rw [Book.z,fill L h M ht _ (by simp [endW])]
    simp [layer,d,center,endW,Nat.choose_symm (Nat.div_le_self n 2)]
  refine ⟨fill L h M ht,?_⟩
  change b.z M (n/2) - (d n)^2 ≤ (∑ i ∈ M,b.H i) - b.z M (endW n true)
  linarith only [z,r]

/-- Reverse the two degrees on the same split. The height is still
measured at r, by complementary rank of each true parent. -/
theorem restrictPairOther (X : Finset ι) (hx : X ⊆ M) :
    let b := ledger L h M
    b.z (M \ X) (endW n true) + b.k M (n/2) - b.k X (n/2) ≤
      (∑ i ∈ M,b.H i) - ∑ i ∈ X,b.H i := by
  intro b
  have split : X ∪ (M \ X) = M := union_sdiff_of_subset hx
  have dis : Disjoint X (M \ X) := disjoint_sdiff
  have bound := pairBound L h M ht nw X _ dis split _ (Nat.sub_le n (n/2))
  have rev : n-(n-n/2) = n/2 := by omega
  have comp (i : ι) : Htrue (L i) (n-n/2) (Nat.sub_le n (n/2)) =
      Htrue (L i) (n/2) (Nat.div_le_self n 2) :=
    Htrue_complement (L i) _ (Nat.div_le_self n 2)
  simp only [rev,comp] at bound
  have sumEq : (∑ i ∈ M,b.H i) = (∑ i ∈ X,b.H i) + ∑ i ∈ M \ X,b.H i :=
    (congrArg (fun S => ∑ i ∈ S,b.H i) split.symm).trans (sum_union dis)
  rw [sumEq,add_sub_cancel_left,sub_le_iff_le_add,
    zVal L h _ (show endW n true ≤ n by simp [endW]),
    priced L h _ (Nat.div_le_self n 2),priced L h _ (Nat.div_le_self n 2)]
  change (zRank L h (M \ X) (n-n/2) (by omega):ℝ) + kRank L h M (n/2) (by omega) ≤
    (∑ i ∈ M \ X,(Htrue (L i) (n/2) (by omega):ℝ)) + kRank L h X (n/2) (by omega)
  exact_mod_cast bound

/-- The stronger of the two bounds holds for any subfamily X, and
also when r = h. It needs neither an asymptotic threshold nor a
width hypothesis. -/
theorem centralMin (X : Finset ι) (hx : X ⊆ M) :
    let b := ledger L h M
    (-endCost X b - b.sigma) ≤ -(X.card:ℝ) + min (b.c X (n/2)) (b.c X (endW n true)) / d n := by
  intro b
  have hd : 0 < d n := by unfold d center; exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have left := restrictPair L h M ht nw X hx
  have right := restrictPairOther L h M ht nw X hx
  have subL := subaddAway L h M X hx
  have subR := subadd L h M (M \ X) X (endW n true) (by simp [endW])
  rw [sdiff_union_of_subset hx] at subR
  have total : b.T X = X.card*d n - ∑ i ∈ X,b.H i := by simp [T,d,sum_sub_distrib]
  have fullR : b.z M (endW n true) = b.k M (endW n true) + (d n)^2 := by
    rw [Book.z,fill L h M ht _ (by simp [endW])]
    simp [layer,d,center,endW,Nat.choose_symm (Nat.div_le_self n 2)]
  have fullL : b.z M (n/2) = b.k M (n/2) + (d n)^2 := by
    rw [Book.z,fill L h M ht _ (by omega)]
    rfl
  have zL : (ledger L h M).z X (n/2) = b.k X (n/2)+b.c X (n/2) := rfl
  have zR : (ledger L h M).z X (endW n true) = b.k X (endW n true)+b.c X (endW n true) := rfl
  dsimp only at left right subL
  rw [zL] at subL
  rw [zR] at subR
  rw [endCost,sigma,total]
  rcases le_total (b.c X (n/2)) (b.c X (endW n true)) with lo | hi
  · rw [min_eq_left lo,fullR]
    field_simp
    unfold b at *
    linarith only [subL,left]
  · rw [min_eq_right hi,fullL]
    field_simp
    unfold b at *
    linarith only [subR,right]

end Paper1.ScalarBand
