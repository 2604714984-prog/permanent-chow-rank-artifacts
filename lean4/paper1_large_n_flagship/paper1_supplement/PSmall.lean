import PermExit1.MergeBook
import PermExit1P3.Assembly

/-! The group of small parents in the height estimate. The rank bounds
hold for every preceding family and every added family, without a
fullness or independence assumption. -/
noncomputable section
namespace Paper1
open PermExit1 PermExit1.F4_0 Perm86.Merge.W PermExit1P3 PermExit1P3.Split44
open Finset Module
open scoped Classical

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800
universe u v
variable {K : Type u} [Field K] [CharZero K] {ι : Type v} {n j : ℕ}
variable (L : ι → Parent K n) (h : 2 ≤ n)

omit [CharZero K] in
/-- The increase in each rank is bounded by the same sum of local
quotient dimensions. The two estimates are used at different layers. -/
theorem rank_union (A S : Finset ι) (hj : j ≤ n) :
    contactRank L h (A ∪ S) j hj ≤ contactRank L h A j hj + ∑ i ∈ S, Htrue (L i) j hj ∧
    kRank L h (A ∪ S) j hj ≤ kRank L h A j hj + ∑ i ∈ S, Htrue (L i) j hj := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [union_insert,sum_insert hi]
    obtain ⟨_,hk,hc,hb,hv⟩ := increment (ordinary L h) (A ∪ S) i j hj
    change kRank L h (insert i (A ∪ S)) j hj =
      kRank L h (A ∪ S) j hj + bInc L h (A ∪ S) i j hj at hk
    change contactRank L h (insert i (A ∪ S)) j hj + bInc L h (A ∪ S) i j hj =
      contactRank L h (A ∪ S) j hj + vInc L h (A ∪ S) i j hj at hc
    change bInc L h (A ∪ S) i j hj ≤ vInc L h (A ∪ S) i j hj at hb
    change vInc L h (A ∪ S) i j hj ≤ Htrue (L i) j hj at hv
    omega

variable [Fintype ι]

/-- All three inputs for the true small group, including both endpoint
increments when those endpoints coincide. -/
theorem small_ranks (M : Finset ι) : SmallRanks (reads L h) (ledger L h M) := by
  let r := reads L h
  let S := r.small M
  let A := A₁ r M
  have localBound (i : ι) {j : ℕ} (hj : j ≤ n) :
      Htrue (L i) j hj ≤ r.phi i j := (widthBoundH (L i) h j hj).1
  constructor
  · intro k hk
    have hc := (rank_union L h A S hk).1.trans
      (Nat.add_le_add_left (sum_le_sum (s := S) fun i _ => localBound i hk) _)
    rw [sub_le_iff_le_add',cost L h _ hk,cost L h _ hk]
    exact_mod_cast hc
  · intro i _
    change (Htrue (L i) (n/2) (by omega) : ℝ) ≤ (r.phi i (n/2) : ℝ)
    exact_mod_cast localBound i (Nat.div_le_self n 2)
  · intro a
    have he : endW n a ≤ n := by unfold endW; split <;> omega
    have hh (i : ι) : Htrue (L i) (endW n a) he = Htrue (L i) (n/2) (by omega) := by
      cases a
      · rfl
      · exact Htrue_complement (L i) (n/2) (by omega)
    have hk := (rank_union L h A S he).2
    simp_rw [hh] at hk
    rw [Transport.increment,sub_le_iff_le_add',priced L h _ he,priced L h _ he]
    change (kRank L h (A ∪ S) (endW n a) he : ℝ) ≤
      kRank L h A (endW n a) he + ∑ i ∈ S, (Htrue (L i) (n/2) (by omega) : ℝ)
    exact_mod_cast hk

theorem small_height (M : Finset ι) (win : WWindowBounds n) :
    Transport.NarrowInput (reads L h) (ledger L h M) :=
  smallHeight win (small_ranks L h M)

end Paper1
