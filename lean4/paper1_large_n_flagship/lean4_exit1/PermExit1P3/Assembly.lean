module

public import PermExit1P3.Width

@[expose] public section
noncomputable section
namespace PermExit1P3

open Book Split44 Finset Transport
open scoped Classical
variable {ι : Type*} {n : ℕ} {M : Finset ι} {r : Reads ι n} {ord : Split44 r M}
  {w : Book n M}

structure SmallRanks (r : Reads ι n) (w : Book n M) : Prop where
  images : ∀ j ≤ n, w.c (C r M) j-w.c (A₁ r M) j ≤ ∑ i ∈ r.small M, (r.phi i j:ℝ)
  height : ∀ i ∈ r.small M, w.H i ≤ r.phi i (n/2)
  width : ∀ a, increment r w a ≤ ∑ i ∈ r.small M, w.H i

theorem smallHeight (win : WWindowBounds n) (s : SmallRanks r w) : NarrowInput r w := by
  have hn := win.n3
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < d n := by unfold d; exact_mod_cast win.mass.1
  have hp (i) (hi : i ∈ r.small M) (j) (hj : j ≤ n)
      (k : |(j:ℝ)-n/2| ≤ 4*(n:ℝ)^(3/4:ℝ)+10) : (r.phi i j:ℝ) ≤ layer n j/(n:ℝ)^12 := by
    rw [le_div_iff₀ (by positivity)]
    unfold layer; exact_mod_cast (mem_filter.mp hi).2 j hj k
  have e : |((n/2:ℕ):ℝ)-n/2| ≤ 4*(n:ℝ)^(3/4:ℝ)+10 := by
    have l : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : 2*(n/2) ≤ n)
    have k : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : n ≤ 2*(n/2)+1)
    rw [abs_le]
    have f : 0 ≤ (n:ℝ)^(3/4:ℝ) := by positivity
    constructor <;> linarith
  obtain ⟨a,b,c,_,_⟩ := pieces r M hn
  have sub : r.small M ⊆ M := subset_union_right.trans b
  refine ⟨?_,?_,?_⟩
  · let st := narrowHead n
    let A := A₁ r M
    let D := C r M
    let x := ((r.small M).card:ℝ)/(n:ℝ)^12
    have cx : 0 ≤ x := by unfold x; positivity
    have inner (i : Bool) : (∑ j ∈ sources (endW n i), if st (endW n i) ≤ j then
        normC w D j-normC w A j else 0) ≤ n*x := by
      have l : (sources (endW n i)).card ≤ n := by
        apply le_trans (card_filter_le ..)
        rw [card_range]; unfold endW; split <;> omega
      apply le_trans (b:=∑ _j ∈ sources (endW n i), x)
      · apply sum_le_sum
        intro j hj
        split
        next hj' =>
          have k := (win.source i j hj ((win.heads i).2.1.trans hj')).1
          have u := mem_range.mp (mem_filter.mp hj).1
          have jn : j ≤ n := by unfold endW at u; split at u <;> omega
          have y := (s.images j jn).trans (sum_le_sum (fun t ht => hp t ht j jn (by linarith)))
          rw [sum_const,nsmul_eq_mul] at y
          unfold normC
          rw [← sub_div,div_le_iff₀ (layerPos jn)]
          exact y.trans_eq (by unfold x; ring)
        next => exact cx
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) cx
    have h : lateSum n st (fun j => normC w D j-normC w A j) ≤ 2/(n:ℝ)^11*(r.small M).card := by
      rw [lateSum,Fintype.sum_bool]
      apply (add_le_add (inner true) (inner false)).trans_eq
      unfold x; field_simp; ring
    rw [lateDifference] at h
    have out := outsideCompare win w A D (a.trans b) b st
    have l := splitContact (n:=n) st (normC w A)
    have u := splitContact (n:=n) st (normC w D)
    change both n (normC w D)-both n (normC w A) ≤ _ + beta n st*(w.gap A (primary n)/d n)
    linarith only [l,u,out,h]
  · have r0 : w.T (C r M)-w.T (A₁ r M) = w.T (r.small M) := by
      unfold T C A₁
      rw [sum_union (r.decompose M hn).2.2.1,add_sub_cancel_left]
    rw [r0, le_div_iff₀ hd]
    have m (i) (hi : i ∈ r.small M) : (1-1/(n:ℝ)^12)*d n ≤ (center n:ℝ)-w.H i := by
      have y : w.H i ≤ d n/(n:ℝ)^12 := (s.height i hi).trans (hp i hi _ (by omega) e)
      unfold d at *
      simp only [div_eq_mul_inv] at y ⊢
      linarith
    have j := sum_le_sum m
    rw [sum_const,nsmul_eq_mul] at j
    exact le_trans (le_of_eq (by ring)) j
  · intro i
    have t := (s.width i).trans (sum_le_sum (fun j hj => (w.height j (sub hj)).2))
    rw [sum_const,nsmul_eq_mul,mul_comm] at t
    exact t

namespace Transport
variable (t : Transport ord w)
structure BatchRanks : Prop where
  full : FullInput r w
  band : t.BandInput
  width : WidthInput (r.middle M) w
  restrictPair : let X := r.middle M
    w.z (M \ X) (n/2)+w.k M (endW n true)-w.k X (endW n true) ≤
      (∑ i ∈ M,w.H i)-(∑ i ∈ X,w.H i)
  subadd : let X := r.middle M
    w.z M (n/2) ≤ w.z (M \ X) (n/2)+w.z X (n/2)

theorem cutsFromRanks (win : WWindowBounds n) (pair : w.Pairing) (b : t.BatchRanks) :
    t.CutInput :=
  ⟨earlyLate27 win b.full,t.chargeBand win b.band,
    centralBatch win _ b.restrictPair b.subadd pair,width28 win (filter_subset ..) b.width⟩

end Transport
end PermExit1P3
