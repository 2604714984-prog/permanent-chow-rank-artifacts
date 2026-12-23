import PTransport

/-! Exact conversion of both projection inequalities to the scalar ledger. -/
noncomputable section
namespace Paper1.Arrange
open PermExit1P3 PermExit1 Perm86.Merge Perm86.Merge.W Finset
open PermExit1P3.Split44 PermExit1P3.Book
open scoped Classical
universe u v
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 1800
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v} [Fintype ι]
    (L : ι → Parent K n) (h : 2 ≤ n) (o : Split44 (reads L h) univ) (hn : 3 ≤ n)

theorem rank_gap (E : Finset ι) (j : ℕ) (hj : j ≤ n) :
    (PermExit1P3C.RRank (PermExit1P3C.ordinary K n ι L h) E j hj : ℝ) =
    (ledger L h univ).gap E j := by
  rw [←r_eq,Book.gap,cost L h E hj,eq_sub_iff_add_eq,layer,←Nat.cast_add,
    ←Nat.cast_pow]
  exact congrArg Nat.cast (F4_0.balanceRanks L h E j hj).2

theorem k_price (E : Finset ι) (j : ℕ) (hj : j ≤ n) :
    (PermExit1P3C.kRank (PermExit1P3C.ordinary K n ι L h) E j hj : ℝ) =
    (ledger L h univ).k E j := by
  rw [←k_eq,priced L h E hj]; rfl

theorem q_price (hn : 3 ≤ n) :
    let a := PermExit1P3C.ordinary K n ι L h
    let j := endW n true
    let hj : j ≤ n := by simp [j,endW]
    ((PermExit1P3C.kRank a univ j hj -
      PermExit1P3C.kRank a (A₁ (reads L h) univ) j hj : ℕ) : ℝ) =
    Transport.q (reads L h) (ledger L h univ) := by
  intro a j hj
  have z := (Transport.increases (reads L h) (ledger L h univ) hn).1
  unfold Transport.q at *
  rw [←k_price L h _ _ hj,←k_price L h _ _ hj] at z ⊢
  exact Nat.cast_sub (Nat.cast_le.mp (sub_nonneg.mp z))

theorem sums :
    ((theta (split L h o hn) : ℕ) : ℝ) = (transport L h o hn).theta ∧
    ((psi (split L h o hn) : ℕ) : ℝ) = (transport L h o hn).psi := by
  let a := PermExit1P3C.ordinary K n ι L h
  constructor
  · rw [theta,Nat.cast_sum,Transport.theta]
    refine sum_congr rfl fun i _ => ?_
    let E := (index o hn).beforeEl i
    rw [Nat.cast_min,Nat.cast_sub ((slots L h).vInc_le_Cbin a E i _ (degree_le n)),
      ←(inc_eq a E i _ (degree_le n)).1]
    rfl
  · rw [psi,Nat.cast_sum,Transport.psi]
    refine sum_congr rfl fun i _ => ?_
    let E := (index o hn).beforeEl i
    rw [Nat.cast_min,Nat.cast_sub ((slots L h).bInc_le_Cbin a E i _ (degree_le n)),
      ←(inc_eq a E i _ (degree_le n)).2]
    rfl

theorem low_sum :
    ((∑ i ∈ o.B.toFinset, PermExit1P3C.bInc (PermExit1P3C.ordinary K n ι L h)
      ((index o hn).beforeEl i) i (endW n true) (by simp [endW]) : ℕ) : ℝ)
    = (transport L h o hn).low := by
  rw [Nat.cast_sum,Transport.low,←sum_filter]
  have eq : ((reads L h).hard univ).filter (fun i => i ∈ o.B) = o.B.toFinset := by
    rw [←o.cover]; ext; simp; exact Or.inr
  rw [eq]
  refine sum_congr rfl fun i _ => ?_
  rw [←(inc_eq (PermExit1P3C.ordinary K n ι L h) ((index o hn).beforeEl i)
    i (endW n true) (by simp [endW])).2]
  rfl

theorem not_full (i : ι) (hi : i ∈ o.H.toFinset) : ¬ F3.FullAt (L i) h := by
  have hard : i ∈ (reads L h).hard univ := by
    rw [← o.cover,List.mem_toFinset]; exact List.mem_append_left _ (List.mem_toFinset.mp hi)
  intro full
  exact (mem_sdiff.mp (mem_sdiff.mp hard).1).2
    (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,full⟩))

end Paper1.Arrange
