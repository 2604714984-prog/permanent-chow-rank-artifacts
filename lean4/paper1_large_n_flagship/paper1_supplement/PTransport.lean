import PArrange
import PermExit1.MergeBook
import PPassage
/-! Realized transport. Every increment and gain is read at the same prefix. -/
noncomputable section
namespace Paper1.Arrange
open PermExit1P3 PermExit1 Perm86.Merge Perm86.Merge.W Finset
open scoped Classical
universe u v
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1800
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v} [Fintype ι]
    (L : ι → Parent K n) (h : 2 ≤ n) (o : Split44 (reads L h) univ) (hn : 3 ≤ n)

theorem degree_le (n : ℕ) : primary n ≤ n := by simp [primary,endW]; omega

theorem inc (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) :
    (F4_0.bInc L h E i j hj : ℝ) =
      (ledger L h univ).k (insert i E) j - (ledger L h univ).k E j := by
  rw [priced L h _ hj,priced L h _ hj]
  have e : F4_0.kRank L h (insert i E) j hj = F4_0.kRank L h E j hj + F4_0.bInc L h E i j hj :=
    (PermExit1.increment (ordinary L h) E i j hj).2.1
  rw [e,Nat.cast_add,add_sub_cancel_left]

def transport (o : Split44 (reads L h) univ) (hn : 3 ≤ n) :
    Transport o (ledger L h univ) where
  v i := F4_0.vInc L h ((index o hn).beforeEl i) i (primary n) (degree_le n)
  bp i := F4_0.bInc L h ((index o hn).beforeEl i) i (primary n) (degree_le n)
  bh i := F4_0.bInc L h ((index o hn).beforeEl i) i (endW n true) (by simp [endW])
  gain i := Passage.potential L h ((index o hn).beforeEl i) i
  J := PermExit1P3C.Jstar K n h
  bounds := by
    intro i _
    let a := PermExit1P3C.ordinary K n ι L h
    let E := (index o hn).beforeEl i
    have val : F4_0.vInc L h E i (primary n) (degree_le n) ≤ n.choose (primary n) :=
      (inc_eq a E i _ (degree_le n)).1.le.trans
        ((slots L h).vInc_le_Cbin a E i _ (degree_le n))
    have b : F4_0.bInc L h E i (primary n) (degree_le n) ≤ n.choose (primary n) :=
      (inc_eq a E i _ (degree_le n)).2.le.trans
        ((slots L h).bInc_le_Cbin a E i _ (degree_le n))
    unfold layer
    exact ⟨by positivity,by exact_mod_cast val,by positivity,by exact_mod_cast b,by positivity⟩
  readsAt := by
    intro xs i ys he E
    rw [part o hn xs i ys he]
    exact ⟨rfl,inc L h E i _ (degree_le n),inc L h E i _ (by simp [endW])⟩
  cap := ⟨by positivity,by exact_mod_cast PermExit1P3C.Jstar_le_pow4 K n h⟩

theorem gain (xs : List ι) (i : ι) (ys : List ι) (he : o.H ++ o.B = xs ++ i::ys) :
    (transport L h o hn).gain i =
      Passage.potential L h ((reads L h).before univ ∪ xs.toFinset) i := by
  change Passage.potential L h ((index o hn).beforeEl i) i = _
  rw [part o hn xs i ys he]

theorem high_test (i : ι) (hi : i ∈ (reads L h).hard univ) :
    i ∈ o.H.toFinset ↔ PermExit1P3C.Cbin n (primary n) <
    2 * PermExit1P3C.vInc (PermExit1P3C.ordinary K n ι L h)
      ((index o hn).beforeEl i) i (primary n) (degree_le n) := by
  refine List.mem_toFinset.trans (((transport L h o hn).classify i hi).1.trans ?_)
  have val : (transport L h o hn).v i =
      (PermExit1P3C.vInc (PermExit1P3C.ordinary K n ι L h)
        ((index o hn).beforeEl i) i (primary n) (degree_le n) : ℝ) :=
    congrArg (fun z : ℕ => (z : ℝ)) (inc_eq (PermExit1P3C.ordinary K n ι L h)
      ((index o hn).beforeEl i) i (primary n) (degree_le n)).1
  rw [val]
  unfold layer PermExit1P3C.Cbin
  norm_cast

def split (o : Split44 (reads L h) univ) (hn : 3 ≤ n) :
    PermExit1P3C.ActualPartition K n ι L h (PermExit1P3C.ordinary K n ι L h)
      (index o hn) (primary n) (degree_le n) where
  D1 := (reads L h).before univ
  H := (reads L h).hard univ
  disj := ((reads L h).decompose univ hn).2.1
  order_D1_H := ahead o hn
  order_A1_rest := rest o hn
  high := o.H.toFinset
  low := o.B.toFinset
  split_union := by rw [← List.toFinset_append,o.cover]
  split_disj := List.disjoint_toFinset_iff_disjoint.mpr
    (List.disjoint_iff_ne.mpr (List.nodup_append.mp o.distinct).2.2)
  high_def := high_test L h o hn

end Paper1.Arrange
