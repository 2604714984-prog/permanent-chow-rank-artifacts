module

public import PermExit1.MergeFull
public import PermExit1.MergeUnweighted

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

abbrev Run (U : P3UpstreamInterface) (L : ι → Parent K n) (w : ι → K) (M : Finset ι) :=
  WRun U n weightedTerm (target K n).val L w M

omit [CharZero K] [Fintype ι] in
theorem supportCover (u : Run U L w M) : TrueTable (fun i : M => w i) (fun i : M => L i) := by
  apply Subtype.ext
  change (∑ i : M, w i • term (L i)).val = _
  rw [← sum_subtype M (fun _ => Iff.rfl) (fun i => w i • term (L i))]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower]
  exact u.table

theorem saturates (u : Run U L w M) (hn : N_T.{u} ≤ n)
    (size : Fintype.card ι ≤ PermExit1.G n) :
    M = univ ∧ (∀ i, w i ≠ 0) ∧ TrueTable w L ∧ Full L u.num.1 univ := by
  have len := (covered K n _ _ hn (derivativeCover (supportCover L u) _)).1
  rw [Fintype.card_coe] at len
  have eq : M = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; exact size.trans len)
  subst M
  have ht : TrueTable w L := by
    apply Subtype.ext
    simp only [PermExit1.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower]
    exact u.table
  rw [card_univ] at len
  obtain ⟨c,_⟩ := ((covered K n ι L hn (derivativeCover ht _)).2 (le_antisymm size len)).2.1
  exact ⟨rfl,fun i => (u.nz i (mem_univ _)).1,ht,fun i hi => fromLine _ c ⟨i,hi⟩⟩

structure Sections (r : Reads ι n) (M : Finset ι) : Prop where
  whole : r.whole M = M
  middle : r.middle M = ∅
  before : r.before M = M
  hard : r.hard M = ∅
  small : r.small M = ∅
  tail : r.tail M = ∅
  first : A₁ r M = M
  last : C r M = M

theorem sections (hn : 3 ≤ n) (full : Full L hn M) : Sections (reads L h) M := by
  let r := reads L h
  have all : r.whole M = M := filter_eq_self.mpr full
  have empty : r.middle M = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,_,le⟩ := mem_filter.mp hi
    rw [r.fullWidth i (full i hi)] at le
    unfold midWidth at le; omega
  have last : r.tail M = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    rw [r.fullWidth i (full i hi)] at le;omega
  have rst : r.rest M = ∅ := by simp [Reads.rest,all,empty,last]
  have sb : r.small M = ∅ := by simp [Reads.small,rst]
  have hd : r.hard M = ∅ := by simp [Reads.hard,rst]
  have e : r.before M = M := by simp [Reads.before,all,empty]
  have a : A₁ r M = M := by simp [A₁,e,hd]
  exact ⟨all,empty,e,hd,sb,last,a,by unfold C;rw [a,sb,union_empty]⟩

theorem fullContact (ht : TrueTable w L) (hj : j ≤ n) :
    (ledger L h univ).c univ j = (layer n j)^2 := by
  have zero : loss L h univ j hj = 0 := by
    rw [loss_zero]
    intro x hx
    rw [IP,mem_Ann,← show PermExit1.eval w L = target K n from ht]
    simp only [PermExit1.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul]
    exact sum_eq_zero fun i hi => by rw [(mem_IF L univ j hj x).mp hx i hi,smul_zero]
  have v := (balanceRanks L h univ j hj).2
  rw [zero,zero_add] at v
  rw [cost L h _ hj,v,layer,Nat.cast_pow]

end Perm86.Merge.W
