import PScalarBand

/-! Ordinary rank increments for the full quadratic block in (28). -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1800
namespace Paper1.ScalarBand
open Finset PermExit1 PermExit1.F4_0 PermExit1P3
open Perm86.Merge Perm86.Merge.W PermExit1P3.Book PermExit1P3.Transport
open scoped Classical
universe u v
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v} [Fintype ι]
    (L : ι → Parent K n) (h : 2 ≤ n) (M : Finset ι)

theorem zOrd (X : Finset ι) (j : ℕ) (hj : j ≤ n) :
    (ledger L h M).z X j = PermExit1P3C.zRank (PermExit1P3C.ordinary K n ι L h) X j hj := by
  rw [zVal L h _ hj]
  exact congrArg Nat.cast (show zRank L h X j hj = _ from
    z_eq (PermExit1P3C.ordinary K n ι L h) X j hj)

theorem kOrd (X : Finset ι) (j : ℕ) (hj : j ≤ n) :
    (ledger L h M).k X j = PermExit1P3C.kRank (PermExit1P3C.ordinary K n ι L h) X j hj := by
  rw [priced L h _ hj]
  exact congrArg Nat.cast (show kRank L h X j hj = _ from
    k_eq (PermExit1P3C.ordinary K n ι L h) X j hj)

theorem subadd (X Y : Finset ι) (j : ℕ) (hj : j ≤ n) :
    (ledger L h M).z (X ∪ Y) j ≤ (ledger L h M).z X j + (ledger L h M).z Y j := by
  rw [zOrd L h M _ _ hj, zOrd L h M _ _ hj, zOrd L h M _ _ hj]
  exact_mod_cast PermExit1P3C.zRank_subadditive (PermExit1P3C.ordinary K n ι L h) X Y j hj

/-- Insert the full products after an arbitrary prefix. In particular
the prefix may be the middle class, whose products need not be full. -/
theorem stepAfter (X D : Finset ι) (full : ∀ i ∈ D, FullAt (L i) h)
    (j : ℕ) (hj : j+2 ≤ n) :
    let w := ledger L h M
    0 ≤ arrow (fun s => normK w (X ∪ D) s - normK w X s)
      (fun s => normC w (X ∪ D) s - normC w X s) j := by
  intro w
  have lo : j ≤ n := by omega
  let a := PermExit1P3C.ordinary K n ι L h
  have step : (w.z (X ∪ D) j - w.z X j) / layer n j ≤
      (w.k (X ∪ D) (j+2) - w.k X (j+2)) / layer n (j+2) := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert i D hi ih =>
      have good := full i (mem_insert_self _ _)
      have before := ih (fun k hk => full k (mem_insert_of_mem hk))
      have gain : (PermExit1P3C.vInc a (X ∪ D) i j lo : ℝ) / layer n j ≤
          (PermExit1P3C.bInc a (X ∪ D) i (j+2) hj : ℝ) / layer n (j+2) := by
        have e := fullShadow a (X ∪ D) i good hj lo hj
        rw [div_le_div_iff₀ (layerPos lo) (layerPos hj), mul_comm, mul_comm _ (layer n j)]
        unfold layer
        exact_mod_cast e
      have zstep : w.z (insert i (X ∪ D)) j = w.z (X ∪ D) j +
          (PermExit1P3C.vInc a (X ∪ D) i j lo : ℝ) := by
        rw [zOrd L h M _ _ lo, zOrd L h M _ _ lo, ← Nat.cast_add]
        exact congrArg Nat.cast (PermExit1P3C.increment a (X ∪ D) i j lo).1
      have kstep : w.k (insert i (X ∪ D)) (j+2) = w.k (X ∪ D) (j+2) +
          (PermExit1P3C.bInc a (X ∪ D) i (j+2) hj : ℝ) := by
        rw [kOrd L h M _ _ hj, kOrd L h M _ _ hj, ← Nat.cast_add]
        exact congrArg Nat.cast (PermExit1P3C.increment a (X ∪ D) i (j+2) hj).2.1
      rw [union_insert, zstep, kstep]
      simp only [sub_div, add_div] at before ⊢
      linarith only [before,gain]
  simp only [Book.z, sub_div, add_div] at step
  simp only [arrow, normK, normC]
  linarith only [step]

private theorem degree (a : Bool) (j : ℕ) (hj : j ∈ sources (endW n a)) : j+2 ≤ n := by
  simp only [sources, mem_filter, Finset.mem_range] at hj
  have e : endW n a ≤ n := by unfold endW; split <;> omega
  omega

theorem fullInput (hn : 3 ≤ n) : FullInput (reads L h) (ledger L h M) := by
  let r := reads L h
  let w := ledger L h M
  let D := r.whole M
  let X := r.middle M
  have full (i : ι) (hi : i ∈ D) : FullAt (L i) h := (mem_filter.mp hi).2
  constructor
  · intro a
    let j := endW n a % 2
    have e := congrArg (Rat.cast : ℚ → ℝ) (F4_W.baseCost L h D j (by unfold j; omega))
    simp only [F4_W.endCost, Rat.cast_div, Rat.cast_natCast, Rat.cast_zero] at e
    rw [normK, priced L h _ (by omega : endW n a%2 ≤ n)]
    exact e
  · intro a j hj
    have valid := degree a j hj
    have zero (s : ℕ) (hs : s ≤ n) : normK w ∅ s = 0 ∧ normC w ∅ s = 0 := by
      have z : w.z ∅ s = 0 := by
        rw [zOrd L h M _ _ hs, PermExit1P3C.zRank_empty, Nat.cast_zero]
      have k : w.k ∅ s = 0 := by
        rw [kOrd L h M _ _ hs, PermExit1P3C.kRank_empty, Nat.cast_zero]
      rw [Book.z,k,zero_add] at z
      simp [normK,normC,k,z]
    have y := stepAfter L h M ∅ D full j valid
    have lo := zero j (by omega)
    have hi := zero (j+2) valid
    unfold w at lo hi
    simp only [empty_union,arrow,lo.1,lo.2,hi.1,sub_zero] at y
    exact y
  · exact fun a j hj => stepAfter L h M X D full j (degree a j hj)
  · change w.T (X ∪ D) = w.T X
    rw [Book.T, Book.T, sum_union (r.decompose M hn).1, add_eq_left]
    apply sum_eq_zero
    intro i hi
    change (center n:ℝ) - (Htrue (L i) (n/2) (by omega):ℝ) = 0
    rw [full_rank (full i hi).1]
    exact sub_self _
  · have hp : primary n ≤ n := by simp [primary,endW]; omega
    have sub : X ∪ D ⊆ M := union_subset (filter_subset ..) (filter_subset ..)
    have add := subadd L h M X D _ hp
    have le := w.mono D (X ∪ D) subset_union_right sub _ hp
    change w.z (X ∪ D) (primary n) ≤ w.z X (primary n)+w.z D (primary n) at add
    change w.gap D (primary n) ≤ w.gap (X ∪ D) (primary n) + w.z X (primary n)
    simp only [Book.gap, Book.z] at add ⊢
    linarith only [le,add]

/-- Equation (28) for arbitrary actual products, with no rank or
fullness condition on the input family as a whole. -/
theorem equation28 (hn : Tall n) :
    let w := ledger L h M
    let X := (reads L h).middle M
    let D₁ := (reads L h).before M
    w.Xi D₁ ≤ -endCost X w + cutCost X w + beta n (align (cut n))*(w.gap D₁ (primary n)/d n) :=
  earlyLate27 hn.window (fullInput L h M hn.window.n3)

end Paper1.ScalarBand
