module

public import PermExit1.MergeSupport
public import PermExit1.MergePair

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge.W
open PermExit1 F4_0 Finset Module LinearMap PermExit1P3
open scoped Classical
universe u v
variable {K : Type u} [Field K] [CharZero K] {n j : ℕ} {ι : Type v} [Fintype ι]
  (L : ι → Parent K n) (h : 2 ≤ n)


open Book Split44 Transport
variable {M : Finset ι} {w : ι → K} {U : P3UpstreamInterface}

theorem paired (ht : TrueTable w L) (nw : ∀ i, w i ≠ 0) : (ledger L h univ).Pairing := by
  refine ⟨fun _ k => fullContact L h ht k,?_⟩
  have v := complement L h w nw ht (Nat.div_le_self n 2)
  rw [zVal L h _ (Nat.div_le_self n 2),zVal L h _ (show endW n true ≤ n by simp [endW])]
  have k : (zRank L h univ (n/2) (by omega):ℝ) +
      zRank L h univ (n-n/2) (Nat.sub_le n _) ≤
      (∑ i, (Htrue (L i) (n/2) (by omega):ℝ)) + (n.choose (n/2):ℝ)^2 := by
    exact_mod_cast v
  rw [le_sub_iff_add_le,sub_add_eq_add_sub,sub_le_iff_le_add]
  exact k

theorem zeroBudget (M : Finset ι) (j : ℕ) :
    (ledger L h M).c ∅ j = 0 ∧ (ledger L h M).k ∅ j = 0 ∧ (ledger L h M).z ∅ j = 0 := by
  by_cases hj : j ≤ n
  · have z : zRank L h ∅ j hj = 0 :=
      (z_eq (PermExit1P3C.ordinary K n ι L h) ∅ j hj).trans (PermExit1P3C.zRank_empty ..)
    have a := (balanceRanks L h ∅ j hj).1
    rw [cost L h _ hj,priced L h _ hj,zVal L h _ hj,z]
    exact ⟨by simp [show contactRank L h ∅ j hj = 0 by omega],
      by simp [show kRank L h ∅ j hj = 0 by omega],by simp⟩
  · simp [Book.z,ledger,hj]

theorem arrowCost (hn : 3 ≤ n) (full : Full L hn M) (a : Bool) (j : ℕ)
    (hj : j ∈ sources (endW n a)) :
    0 ≤ arrow (normK (ledger L h M) M) (normC (ledger L h M) M) j := by
  have le : j+2 ≤ n := by
    simp only [sources,mem_filter,Finset.mem_range] at hj
    have x : endW n a ≤ n := by unfold endW; split <;> omega
    omega
  have x := (F4_W.stepCost (fun _ z => F3.doubleShadow z) L hn M full j le).1
  unfold F4_W.endCost F4_W.density at x
  rw [dite_eq_left (by omega : j ≤ n)] at x
  have b := (Rat.cast_le (K:=ℝ)).mpr x
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast] at b
  rw [arrow,normC,normK,normK,priced L h _ le,priced L h _ (by omega : j ≤ n),
      cost L h _ (by omega : j ≤ n)]
  unfold layer
  linarith

theorem fullInput (hn : 3 ≤ n) (full : Full L hn M) :
    FullInput (reads L h) (ledger L h M) := by
  have s := sections L h hn full
  have x := zeroBudget L h M
  have k (j) : normK (ledger L h M) ∅ j = 0 := by rw [normK,(x j).2.1,zero_div]
  have c (j) : normC (ledger L h M) ∅ j = 0 := by rw [normC,(x j).1,zero_div]
  constructor
  · intro a
    let j := endW n a%2
    have e := congrArg (Rat.cast : ℚ → ℝ) (F4_W.baseCost L h M j (by unfold j;omega))
    simp only [F4_W.endCost,Rat.cast_div,Rat.cast_natCast,Rat.cast_zero] at e
    rw [s.whole,normK,priced L h M (by omega : endW n a%2 ≤ n)]
    exact e
  · rw [s.whole];exact arrowCost L h hn full
  · rw [s.before,s.middle]
    simp only [k,c,sub_zero]
    exact arrowCost L h hn full
  · rw [s.before,s.middle,Book.T,Book.T,sum_empty]
    apply sum_eq_zero
    intro i hi
    change (center n:ℝ) - (Htrue (L i) (n/2) (by omega):ℝ) = 0
    rw [full_rank (full i hi).1]; exact sub_self _
  · rw [s.whole,s.before,s.middle,(x _).2.2,add_zero]

theorem smallInput (s : Sections (reads L h) M) : SmallRanks (reads L h) (ledger L h M) := by
  constructor
  · intro j _
    simp [s.first,s.last,s.small]
  · simp [s.small]
  · intro a
    simp [Transport.increment,s.first,s.last,s.small]

theorem widthZero (M : Finset ι) : WidthInput ∅ (ledger L h M) := by
  have e := zeroBudget L h M
  constructor
  · simp [(e _).1]
  · intro a; simp [normK,(e _).2.1]
  · simp [(e _).2.2]

end Perm86.Merge.W
