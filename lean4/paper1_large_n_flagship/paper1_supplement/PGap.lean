import PHigh
import PermExit1.MergeMark

/-! The two gap bounds in equation (25) on an arbitrary scalar family
with the stated ordering, before ruling out any of its classes. -/
noncomputable section
namespace PermExit1P3C.Scalar
open Perm86.Merge Finset
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1800
universe u v
variable {K : Type u} [Field K] [CharZero K] {n p : ℕ} {ι : Type v} [Fintype ι]
    [DecidableEq ι] {L : ι → Parent K n} {w : ι → K} {n2 : 2 ≤ n}

def scale (s : PermExit1P3.BoardScale n p (p+2)) : BoardScale n p (p+2) :=
  ⟨s.degrees,s.short,s.products,s.inject,s.board,s.hit,s.mass,s.cost⟩

theorem partition_gaps (ht : PermExit1.TrueTable w L)
    (s : PermExit1P3.BoardScale n p (p+2))
    (ord : IndexOrder ι)
    (split : ActualPartition K n ι L n2 (ordinary K n ι L n2)
      ord p (by have := s.degrees; omega))
    (ordered : ∀ i ∈ split.high, ∀ j ∈ split.low, ord.enum.symm i < ord.enum.symm j)
    (miss : ∀ i ∈ split.high, ¬PermExit1.F3.FullAt (L i) n2) :
    let a := ordinary K n ι L n2
    let h : p+2 ≤ n := by have := s.degrees; omega
    let q := kRank a univ (p+2) h - kRank a (split.D1 ∪ split.H) (p+2) h
    let low := ∑ i ∈ split.low, bInc a (ord.beforeEl i) i (p+2) h
    let cost := ((theta split + psi split : ℕ) : ℝ) / n.choose p + (low:ℝ)/n.choose (p+2)
    (RRank a split.D1 p (by omega) : ℝ)/n.choose (p+2) ≤
        L_n_cost n * (cost + (q:ℝ)/n.choose (p+2)) ∧
      RRank a (split.D1 ∪ split.H) p (by omega) ≤ Jstar K n n2 * q := by
  intro a h q low cost
  have he : 1 ≤ p+2 ∧ p+2 < n := by have := s.degrees; omega
  obtain ⟨B,ho,hd,hh,hi,_,_,_,err⟩ := projection ht (slots L n2) rfl he ord split ordered
  have th : theta B.split = theta split := by unfold theta; rw [hh,ho]
  have ps : psi B.split = psi split := by unfold psi; rw [hh,ho]
  have hm : ∀ i ∈ B.split.high, ¬PermExit1.F3.FullAt (L i) n2 := by rwa [hi]
  have x := Perm86.Merge.mark B (scale s) q low hm (by rw [hd,hh]) (by rw [th]; exact err)
  rw [th,ps,hd,hh] at x
  exact x

end PermExit1P3C.Scalar
