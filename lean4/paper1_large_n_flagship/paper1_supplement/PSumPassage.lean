import PPassage
import PermExit1.MergeBook
import PermExit1P3.Batch

/-! The sum of the scalar gains over the ordered block is the change in
the normalized height loss plus the late-arrow sum. -/
noncomputable section
namespace Paper1.Passage
open PermExit1 Finset PermExit1P3 Perm86.Merge.W
open PermExit1P3.Book PermExit1P3.Split44
universe u v
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v}

theorem degree_late (n : ℕ) (f : ℕ → ℝ) :
    ∑ t : Fin (count n), f (degree n t) = lateSum n (headAt n) f := by
  have arm (a : Bool) :
      (∑ t ∈ range (len n a), f (atStep n a t)) =
      ∑ j ∈ sources (endW n a), if headAt n (endW n a) ≤ j then f j else 0 := by
    rw [← sum_filter]
    apply sum_bij (fun t _ => atStep n a t)
    · exact fun t ht => mem_filter.mpr (along n a ⟨t,mem_range.mp ht⟩)
    · intro t ht u hu he
      unfold atStep at he
      omega
    · intro j hj
      obtain ⟨hs,hl⟩ := mem_filter.mp hj
      change head n a ≤ j at hl
      have hp := arrive n a
      unfold atStep at hp
      simp only [sources, mem_filter, mem_range] at hs
      refine ⟨(j - head n a) / 2, mem_range.mpr (by omega), ?_⟩
      unfold atStep
      omega
    · intro t ht; rfl
  rw [degree_sum, arm, arm, lateSum, Fintype.sum_bool, add_comm]

def cumulative [Fintype ι] (w : Book n (univ : Finset ι)) (E : Finset ι) : ℝ :=
  w.T E / d n + ∑ t : Fin (count n), arrow (normK w E) (normC w E) (degree n t)

theorem cumulative_diff [Fintype ι] (w : Book n (univ : Finset ι)) (E F : Finset ι) :
    cumulative w F - cumulative w E =
    (w.T F - w.T E) / d n + lateSum n (headAt n) (arrow
      (fun j => normK w F j - normK w E j) (fun j => normC w F j - normC w E j)) := by
  rw [cumulative, cumulative, add_sub_add_comm, ← sub_div, ← sum_sub_distrib, ← degree_late]
  congr 1
  apply sum_congr rfl
  intro t _
  unfold arrow
  ring

variable [Fintype ι] [DecidableEq ι] (L : ι → Parent K n) (n2 : 2 ≤ n)

/-- The two physical increments at a single insertion. -/
theorem insert_bill (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) :
    let w := ledger L n2 univ
    normK w (insert i E) j - normK w E j = b L n2 E i j ∧
    normC w (insert i E) j - normC w E j = v L n2 E i j - b L n2 E i j := by
  have inc := PermExit1.increment (ordinary L n2) E i j hj
  have hk : F4_0.kRank L n2 (insert i E) j hj = F4_0.kRank L n2 E j hj +
      F4_0.bInc L n2 E i j hj := inc.2.1
  have hc : F4_0.contactRank L n2 (insert i E) j hj + F4_0.bInc L n2 E i j hj =
      F4_0.contactRank L n2 E j hj + F4_0.vInc L n2 E i j hj := inc.2.2.1
  dsimp only
  simp only [normK, normC, priced L n2 _ hj, cost L n2 _ hj, b, v, dite_eq_left hj, layer,
    ← sub_div]
  constructor
  · rw [hk, Nat.cast_add, add_sub_cancel_left]
  · have h := congrArg (Nat.cast : ℕ → ℝ) hc
    rw [Nat.cast_add, Nat.cast_add] at h
    congr 1
    linarith

theorem cumulative_insert (W : WWindowBounds n) (E : Finset ι) (i : ι) (hi : i ∉ E) :
    potential L n2 E i =
      cumulative (ledger L n2 univ) (insert i E) - cumulative (ledger L n2 univ) E := by
  rw [potential, cumulative_diff, ← degree_late]
  congr 1
  · rw [Book.T, Book.T, sum_insert hi, add_sub_cancel_right, sub_div]
    have hp : (0 : ℝ) < center n := by exact_mod_cast W.mass.1
    rw [d, div_self hp.ne']
    rfl
  · apply sum_congr rfl
    intro t _
    have hj := (bounds W t).2.1
    have hu := insert_bill L n2 E i (degree n t) (by omega)
    have hv := insert_bill L n2 E i _ hj
    rw [arrow, hu.1, hu.2, hv.1, g]
    ring

omit [Fintype ι] in
theorem sum_walk (f : Finset ι → ℝ) (g : ι → ℝ) (E : Finset ι) (xs : List ι)
    (nd : xs.Nodup) (dis : Disjoint E xs.toFinset)
    (step : ∀ (ys : List ι) i zs, xs = ys ++ i :: zs →
      let S := E ∪ ys.toFinset
      g i = f (insert i S) - f S) :
    ∑ i ∈ xs.toFinset, g i = f (E ∪ xs.toFinset) - f E := by
  induction xs generalizing E with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hi,hx⟩ := List.nodup_cons.mp nd
    have hi' : i ∉ xs.toFinset := by simpa using hi
    rw [List.toFinset_cons] at dis ⊢
    have hd : Disjoint (insert i E) xs.toFinset := by
      rw [disjoint_insert_right] at dis
      exact disjoint_insert_left.mpr ⟨hi',dis.2⟩
    have hr := ih (insert i E) hx hd (by
      intro ys j zs e
      simpa only [List.toFinset_cons, union_insert, insert_union] using
        step (i :: ys) j zs (by rw [e]; rfl))
    have hf := step [] i xs rfl
    simp only [List.toFinset_nil, union_empty] at hf
    rw [sum_insert hi', hf, hr, union_insert, insert_union]
    ring

theorem sum_passage (W : WWindowBounds n) (ord : Split44 (reads L n2) univ)
    (t : Transport ord (ledger L n2 univ))
    (gain : ∀ (xs : List ι) i ys, ord.H ++ ord.B = xs ++ i :: ys →
      t.gain i = potential L n2 ((reads L n2).before univ ∪ xs.toFinset) i) :
    t.BandInput := by
  let E := (reads L n2).before univ
  let S := ord.H ++ ord.B
  have cover : S.toFinset = (reads L n2).hard univ := by
    rw [← ord.cover]
    ext i
    simp only [S, List.mem_toFinset]
  have union : E ∪ (reads L n2).hard univ = A₁ (reads L n2) univ := by
    ext i
    simp only [A₁, E, mem_union]
  have dis : Disjoint E S.toFinset := by
    rw [cover]
    exact ((reads L n2).decompose univ W.n3).2.1
  have h := sum_walk (cumulative (ledger L n2 univ)) t.gain E S ord.distinct dis (by
    intro xs i ys he
    have hx : (xs ++ i :: ys).Nodup := he ▸ ord.distinct
    have hdis : Disjoint E (xs ++ i :: ys).toFinset := he ▸ dis
    have hi : i ∉ E ∪ xs.toFinset := by
      rw [mem_union, not_or]
      constructor
      · exact fun a => Finset.disjoint_left.mp hdis a (by simp)
      · exact fun a => (List.nodup_append.mp hx).2.2 i (List.mem_toFinset.mp a)
          i List.mem_cons_self rfl
    exact (gain xs i ys he).trans (cumulative_insert L n2 W _ i hi))
  rw [cover, union, cumulative_diff] at h
  exact ⟨h⟩

end Paper1.Passage
