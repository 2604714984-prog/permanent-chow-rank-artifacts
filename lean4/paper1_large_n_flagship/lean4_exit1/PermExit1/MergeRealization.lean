module

public import PermExit1.MergeRun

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


open Perm86.TopLevel Book Split44 Transport
variable {M : Finset ι} {w : ι → K} {U : P3UpstreamInterface}
    (hn : N_T.{u} ≤ n) (size : Fintype.card ι ≤ PermExit1.G n)

theorem selected (hn : N_T.{u} ≤ n) (size : Fintype.card ι ≤ PermExit1.G n) (u : Run U L w M) : Sections (reads L h) M := by
  obtain ⟨eq,_,_,full⟩ := saturates L u hn size
  exact sections L h u.num.1 (eq.symm ▸ full)

def upstream (u : Run U L w M) (o : Split44 (reads L h) M) :
    UpstreamRun U w (transit L h (selected L h hn size u) o) (ranks L) (boardAt K n) := by
  obtain ⟨eq,nw,ht,full⟩ := saturates L u hn size
  subst M
  let s := selected L h hn size u
  have p := paired L h ht nw
  exact {
    pair := p
    positions := by intro i hi; rw [s.hard] at hi; simp at hi
    projection := projection L h s o p
    batches := batch L h u.num.1 full s o p
    smallRanks := smallInput L h s
    operators := tailDomain L h univ
    add := inferInstance
    modK := inferInstance
    switch := tailMaps L h u s p
    spaces := ⟨rfl,rfl⟩
    width := by simp [s.tail,(zeroBudget L h univ _).1]
    height := by simp [s.tail] }

/-- All candidate lengths through equality, all weights, all supports, all valid orders. -/
def realizeCandidates (U : P3UpstreamInterface) (L : ι → Parent K n)
    (hn : N_T.{u} ≤ n) (size : Fintype.card ι ≤ PermExit1.G n) :
    Realization U n weightedTerm (target K n).val L K :=
  let n2 := (show 2 ≤ 3 by decide).trans (N_T_spec.1.trans hn)
  { reads := reads L n2
    ranks := ranks L
    board := boardAt K n
    finiteBoard := boardFinite K n
    rankBoard := boardDim K n
    ledger := fun {w S} _ => ledger L n2 S
    contact := fun {_ S} _ E _ _ hj => boardContact L n2 S E hj
    transport := fun u => transit L n2 (selected L n2 hn size u)
    upstream := fun u => upstream L n2 hn size u }

omit [CharZero K] in
theorem originalEquality (ht : TrueTable w L) :
    ∑ i, w i • weightedTerm (L i) = (target K n).val := by
  rw [← show PermExit1.eval w L = target K n from ht]
  simp only [PermExit1.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  rfl

include hn in
theorem allLengths (num : NumericM U n) (ht : TrueTable w L) :
    PermExit1.G n ≤ Fintype.card ι := by
  rcases le_total (Fintype.card ι) (PermExit1.G n) with len|len
  · exact lowerMAll (realizeCandidates U L hn len) num (originalEquality L ht)
  · exact len

end Perm86.Merge.W
