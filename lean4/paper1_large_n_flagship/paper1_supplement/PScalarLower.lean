import PShort
import PScalarBandPair
/-! Direct scalar proof of the lower bound. No first-derivative cover
hypothesis or equality classification is needed, even to remove zeros. -/
noncomputable section
namespace Paper1.Direct
open PermExit1P3 PermExit1 Perm86.Merge Perm86.Merge.W Finset
open scoped Classical
universe u v
set_option maxHeartbeats 1650000
set_option synthInstance.maxSize 1800
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v} [Fintype ι]
    {L : ι → Parent K n} {w : ι → K}

theorem run (hn : Passage.start.{u} ≤ n) (ht : TrueTable w L)
    (nw : ∀ i, w i ≠ 0) (nz : ∀ i j, L i j ≠ 0) {h : 2 ≤ n}
    (o : Split44 (reads L h) univ) :
    Conclusion (Arrange.transport L h o (numerical hn).2.2) := by
  let W := (Passage.tall hn).window
  let t := Arrange.transport L h o W.n3
  have g := Arrange.gain L h o W.n3
  have band := Passage.sum_passage L h W o t g
  have batch := ScalarBand.batch L h univ W.n3 (as_polynomials ht) (fun i _ => nw i) t band
  have mk := Arrange.marked L h o (Passage.tall hn).boards ht nz (Passage.large hn)
  exact physical (numerical hn).1 ht nw t mk batch

theorem scalar_lower (hn : Passage.start.{u} ≤ n) (ht : TrueTable w L) :
    2^(n-1) ≤ Fintype.card ι := by
  obtain ⟨S,table,nz⟩ := trim ht
  have h3 := (numerical hn).2.2
  obtain ⟨o,_⟩ := partition44 (reads (fun i : S => L i) (by omega : 2 ≤ n)) univ h3
  have b := (run hn table (fun i => (nz i).1) (fun i => (nz i).2) o).lower
  rw [card_univ,Fintype.card_coe] at b
  exact b.trans (card_le_univ S)

theorem shortest (hn : Passage.start.{u} ≤ n)
    (len : Fintype.card ι = 2^(n-1)) : ScalarOrder.Irredundant L := by
  apply ScalarOrder.irredundant_of_shortest
  intro m c P ht
  simpa only [len,Fintype.card_fin] using scalar_lower hn ht

theorem run_of_equality (hn : Passage.start.{u} ≤ n) (ht : TrueTable w L)
    (len : Fintype.card ι = 2^(n-1)) {h : 2 ≤ n}
    (o : Split44 (reads L h) univ) :
    Conclusion (Arrange.transport L h o (numerical hn).2.2) := by
  have nz := (ScalarOrder.support ht (shortest hn len)).1
  exact run hn ht (fun i => (nz i).1) (fun i => (nonzeroProduct _).mp (nz i).2) o

end Paper1.Direct
