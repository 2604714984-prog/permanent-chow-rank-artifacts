import PCompare
import PPaid

/-! Both rank gaps and both cost inequalities, on the very same ordering. -/
noncomputable section
namespace Paper1.Arrange
open PermExit1P3 PermExit1 Perm86.Merge Perm86.Merge.W Finset
open PermExit1P3.Split44 PermExit1P3.Book
open scoped Classical
universe u v
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1800
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v} [Fintype ι]
    (L : ι → Parent K n) (h : 2 ≤ n) (o : Split44 (reads L h) univ)
    {w : ι → K}

theorem marked (c : WBoardScale n) (ht : TrueTable w L)
    (nz : ∀ i j, L i j ≠ 0) (hn : Perm86.P2.Ground.start.{u} ≤ n) :
    (transport L h o c.window.n3).Marked := by
  let h3 := c.window.n3
  let t := transport L h o h3
  obtain ⟨poly,ex⟩ := Passage.paid L h c o t (gain L h o h3) nz hn
  have ed : primary n + 2 = endW n true := (c.window.last true).1
  have s : BoardScale n (primary n) (primary n+2) := by rw [ed]; exact c.each true
  have bounds := PermExit1P3C.Scalar.partition_gaps ht s (index o h3)
    (split L h o h3) (high_first o h3) (not_full L h o)
  dsimp only at bounds
  rw [Nat.cast_add,(sums L h o h3).1,(sums L h o h3).2] at bounds
  simp only [ed] at bounds
  obtain ⟨x,y⟩ := bounds
  have y' := (Nat.cast_le (α := ℝ)).mpr y
  have a : (split L h o h3).D1 ∪ (split L h o h3).H = A₁ (reads L h) univ := rfl
  rw [a,Nat.cast_mul,rank_gap,q_price L h h3] at y'
  rw [a,show (split L h o h3).low = o.B.toFinset from rfl,low_sum,rank_gap,
    q_price L h h3,← c.window.ends] at x
  exact ⟨x,y',poly,ex⟩

end Paper1.Arrange
