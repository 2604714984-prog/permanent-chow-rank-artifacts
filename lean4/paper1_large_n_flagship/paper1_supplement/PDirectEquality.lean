import PDirectOrder
import PermExit1.F4_W
import PermExit1.F4Weight

/-! Equality and uniqueness from the scalar order. Irredundancy is needed
to exclude proportional high and low products. It can be supplied by the
scalar lower bound for shorter tables. -/
noncomputable section
namespace Paper1.Direct
open PermExit1 PermExit1.F4_0 PermExit1.F4_W Perm86.Merge.W Finset Module
open PermExit1P3 (primary Split44 Transport)
open scoped Classical

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
universe u v
variable {ι : Type v} [Fintype ι] {n : ℕ} {K : Type u} [Field K] [CharZero K]
    {L : ι → Parent K n} {w : ι → K} {h : 2 ≤ n} {o : Split44 (reads L h) univ}

/-- Every position belongs to the full class. The proof uses the ordinary
arrows, splitting off the case of two odd lists. -/
theorem complete_after {p5 : 5 ≤ primary n} {π : IndexOrder ι} {D H B : Finset ι}
    (ht : TrueTable w L) (len : Fintype.card ι = G n) (minimal : ScalarOrder.Irredundant L)
    (van : ScalarOrder.AfterVanishing L p5 π D H B) :
    H = ∅ ∧ D = univ ∧ Complete L univ := by
  have n3 := ScalarOrder.large p5
  have n2 : 2 ≤ n := by omega
  obtain ⟨nz,ind⟩ := ScalarOrder.support ht minimal
  let order := ScalarOrder.assemble ht len (fun i => (nz i).1) ind van
  obtain ⟨empty,e⟩ := ScalarOrder.incidence ht len minimal van
  have eq (j) (hj : j ≤ primary n) (k : j ≤ n) : Z L univ j k = Z L D j k := (e j hj k).1
  have shadow : DoubleShadow n := fun _ k => F3.doubleShadow k
  have full : Full L n3 D := fun i hi => (van.full i).mp hi
  have factors (i) := (nonzeroProduct _).mp (nz i).2
  obtain ⟨span,two,first⟩ := W.everyArrow shadow order eq
  have ne : D ≠ ∅ := by
    intro hd
    have z : (⊥ : Submodule K (Hom K n 1)) = ⊤ := by
      simpa [Span,hd,Z] using span
    have m := congrArg (fun X : Submodule K (Hom K n 1) => Module.finrank K X) z
    rw [finrank_bot,finrank_top,← (linear K n).finrank_eq,
      Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] at m
    exact (Nat.mul_pos (show 0 < n by omega) (by omega)).ne m
  have same : Same L n3 D := by
    have hr : order.sizes.r = n / 2 := rfl
    have hs := order.sizes.sum
    have hp := order.sizes.p2
    have step := order.sizes.step
    by_cases odd : n%4 = 2
    · have one := first .minus 1 ⟨(order.sizes.r-3)/2,by simp only [Ends.endAt]; omega⟩ n3
      obtain ⟨_,_,_,_,_,_,_,same⟩ := W.oddBlocks shadow full odd span one two
      exact same
    · have start : First L n3 D 0 n2 := by
        by_cases even : order.sizes.r%2 = 0
        · exact first .minus 0 ⟨(order.sizes.r-2)/2,by simp only [Ends.endAt]; omega⟩ _
        · exact first .plus 0 ⟨(order.sizes.h-2)/2,by simp only [Ends.endAt]; omega⟩ _
      exact (W.evenSource factors full ne start).2
  obtain ⟨axis,all⟩ := W.axis factors full span same two (eq 2 (by omega) n2) van.full
  exact ⟨empty,all,W.lines order all axis span same⟩

/-- The coefficient formula holds in every allowed presentation of the
completed sign family. -/
theorem coordinates (n3 : 3 ≤ n) (ht : TrueTable w L) (c : LineData L univ)
    (hc : Function.Bijective c.s) (i : (univ : Finset ι)) :
    (G n : K) * (∏ a, (c.d a : K)) * w i * (c.ρ i : K) =
      ∏ a, rowSign K (c.s i) a := by
  let e := Equiv.ofBijective c.s hc
  let v := fun s => w (e.symm s) * (c.ρ (e.symm s) : K)
  have hv : ∑ s, v s • signTerm s c.d c.o = target K n := by
    rw [← Equiv.sum_comp e]
    have hi (j : (univ : Finset ι)) :
        v (e j) • signTerm (e j) c.d c.o = w j • term (L j) := by
      rw [c.eq]
      simp only [v,e.symm_apply_apply,mul_smul]
      rfl
    simp_rw [hi]
    rw [← sum_subtype univ (fun _ => Iff.rfl) (fun j => w j • term (L j))]
    exact ht
  have formula := (F4_Chi.Char.weight n3 c.d v c.o).mp hv (e i)
  unfold v at formula
  rw [e.symm_apply_apply,← mul_assoc] at formula
  exact formula

def UniqueTable (w : ι → K) (L : ι → Parent K n) : Prop :=
  Complete L univ ∧
    (∀ c : LineData L univ, Function.Bijective c.s → ∀ i : (univ : Finset ι),
      (G n : K) * (∏ a, (c.d a : K)) * w i * (c.ρ i : K) = ∏ a, rowSign K (c.s i) a) ∧
    ∀ v : ι → K, TrueTable v L → v = w

theorem equality (p5 : 5 ≤ primary n) (t : Transport o (ledger L h univ))
    (result : Conclusion t) (ht : TrueTable w L) (len : Fintype.card ι = G n)
    (minimal : ScalarOrder.Irredundant L) : UniqueTable w L := by
  obtain ⟨π,van⟩ := afterVanishing p5 t result len
  refine ⟨(complete_after ht len minimal van).2.2,coordinates (ScalarOrder.large p5) ht,?_⟩
  intro v hv
  funext i
  apply sub_eq_zero.mp
  apply Fintype.linearIndependent_iff.mp (ScalarOrder.support ht minimal).2 (fun j => v j-w j) _ i
  simp only [Function.comp_apply,sub_smul,sum_sub_distrib]
  exact sub_eq_zero.mpr ((show PermExit1.eval v L = target K n from hv).trans
    (show PermExit1.eval w L = target K n from ht).symm)

theorem equality_of_shortest (p5 : 5 ≤ primary n) (t : Transport o (ledger L h univ))
    (result : Conclusion t) (ht : TrueTable w L) (len : Fintype.card ι = G n)
    (lower : ∀ m (c : Fin m → K) (P : Fin m → Parent K n), TrueTable c P → G n ≤ m) :
    UniqueTable w L :=
  equality p5 t result ht len (ScalarOrder.irredundant_of_shortest
    fun m c P hc => len.le.trans (lower m c P hc))

end Paper1.Direct
