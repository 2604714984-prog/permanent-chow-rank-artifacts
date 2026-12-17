module

public import PermExit1.MergeAccount
public import PermExit1.MergeSchedule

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


open F4_W Perm86.TopLevel
variable {w : ι → K}

def listed (xs : List ι) (nd : xs.Nodup) (cover : xs.toFinset = univ) : IndexOrder ι :=
  ⟨xs.length,Equiv.ofBijective xs.get ⟨List.nodup_iff_injective_get.mp nd,
    fun i => List.mem_iff_get.mp (List.mem_toFinset.mp (by rw [cover];exact mem_univ i))⟩⟩

theorem ordered (num : NumericM actualW.{u} n) (hn : N_T.{u} ≤ n)
    (len : Fintype.card ι = PermExit1.G n) (ht : TrueTable w L) :
    Nonempty (WOrder w L num.1 univ ∅ ∅) := by
  let F := realizeCandidates actualW.{u} L hn len.le
  have n2 : 2 ≤ n := (show 2 ≤ 3 by decide).trans num.1
  obtain ⟨u,o,_,nd,allE,⟨_,p5,_⟩,_,_,_,_,xi,pos,mass,inc,ind,nz⟩ :=
    handoffW F num (originalEquality L ht) len
  let π := listed o.enum nd allE
  have sub (j : ℕ) (le : j ≤ primary n) (hj : j ≤ n) : Pspace K n j hj ≤ Z L univ j hj := by
    have b : boardAt K n j ≤ ranks L univ j := inc j le
    rw [boardAt,ranks,dite_eq_left hj,dite_eq_left hj,
      Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype _)] at b
    exact b
  have p : primary n ≤ n := (ends p5).pn
  obtain ⟨_,_,_,full⟩ := saturates L u hn len.le
  refine ⟨⟨π,?_,ends p5,ht,len,?_,?_,?_,?_,by simp,by simp,
    acct L n2 p5 xi pos mass,sub⟩⟩
  · exact ⟨π.m,π.m,le_rfl,le_rfl,fun i => by simp [i.isLt,not_le.mpr i.isLt]⟩
  · exact fun i => ⟨(nz i).1,fun e => (nz i).2 (congrArg Subtype.val e)⟩
  · exact LinearIndependent.of_comp (MvPolynomial.homogeneousSubmodule (Cell n) K n).subtype ind
  · exact fun i => ⟨full i,fun _ => mem_univ _⟩
  · exact (loss_zero L n2 univ (primary n) p).mpr
      ((polar_inc L univ _ p).mp (sub _ le_rfl p))

theorem finish {n3 : 3 ≤ n} (o : WOrder w L n3 univ ∅ ∅) :
    ∃ c : LineData L univ, Function.Bijective c.s ∧ ∀ i : (univ : Finset ι),
      (PermExit1.G n : K) * (∏ a, (c.d a : K)) * w i * (c.ρ i : K) =
        ∏ a, rowSign K (c.s i) a := by
  have ds : DoubleShadow n := fun _ hj => F3.doubleShadow hj
  have full : Full L n3 univ := fun i hi => (o.all i).mp hi
  have nz (i) := (nonzeroProduct _).mp (o.nz i).2
  obtain ⟨sp,two,first⟩ := F4_W.W.everyArrow ds o (F4_W.W.noHigh o).2
  have ne : (univ : Finset ι) ≠ ∅ := by
    apply nonempty_iff_ne_empty.mp
    rw [← card_pos,card_univ,o.len]
    unfold PermExit1.G
    positivity
  have half := o.sizes.half
  have step := o.sizes.step
  have sum := o.sizes.sum
  have p2 := o.sizes.p2
  have same : Same L n3 univ := by
    by_cases odd : n%4 = 2
    · have one := first .minus 1 ⟨(o.sizes.r-3)/2,by simp only [Ends.endAt]; omega⟩ n3
      obtain ⟨_,_,_,_,_,_,_,e⟩ := F4_W.W.oddBlocks ds full odd sp one two
      exact e
    · have start : First L n3 univ 0 (by omega) := by
        by_cases e : o.sizes.r%2 = 0
        · exact first .minus 0 ⟨(o.sizes.r-2)/2,by simp only [Ends.endAt]; omega⟩ _
        · exact first .plus 0 ⟨(o.sizes.h-2)/2,by simp only [Ends.endAt]; omega⟩ _
      exact (F4_W.W.evenSource nz full ne start).2
  obtain ⟨ax,eq⟩ := F4_W.W.axis nz full sp same two rfl o.all
  exact F4_W.W.weights o eq sp same ax (F4_Chi.Char.law K n)

end Perm86.Merge.W
