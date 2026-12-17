module

public import PermExit1P3.Cuts
public import PermExit1P3.Sizes

@[expose] public section
noncomputable section
namespace PermExit1P3

open Book Split44 Finset Transport
open scoped Classical
variable {ι : Type*} {n : ℕ} {M : Finset ι} {r : Reads ι n} {ord : Split44 r M}
  {w : Book n M}

def arrow (k c : ℕ → ℝ) (j : ℕ) := k (j+2)-k j-c j

theorem lateArrow (s : ℕ → ℕ) (k c : ℕ → ℝ)
    (v : ∀ a, s (endW n a) ≤ endW n a ∧ s (endW n a)%2=endW n a%2) :
    lateSum n s (arrow k c)=endSum n k-startSum n s k-lateSum n s c :=
  lateTelescope s k c (arrow k c) v (fun _ => rfl)

theorem endNorm (win : WWindowBounds n) (w : Book n M) (E : Finset ι) :
    endSum n (normK w E) = (w.k E (n/2)+w.k E (endW n true))/d n := by
  have a : layer n (n/2)=d n := rfl
  have b : layer n (endW n true)=d n := by unfold layer d; rw [win.ends]
  rw [endSum,normK,normK,a,b,add_div]

theorem betaNonneg (n : ℕ) (s : ℕ → ℕ) : 0 ≤ beta n s := by
  unfold beta massBefore layer
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro _ _
  apply sum_nonneg
  intro _ _
  split <;> positivity

structure FullInput (r : Reads ι n) (w : Book n M) : Prop where
  base : ∀ a, normK w (r.whole M) (endW n a%2)=0
  first : ∀ a, ∀ j ∈ sources (endW n a),
    0 ≤ arrow (normK w (r.whole M)) (normC w (r.whole M)) j
  later : ∀ a, ∀ j ∈ sources (endW n a),
    0 ≤ arrow (fun i => normK w (r.before M) i - normK w (r.middle M) i)
      (fun i => normC w (r.before M) i - normC w (r.middle M) i) j
  height : w.T (r.before M) = w.T (r.middle M)
  added : w.gap (r.whole M) (primary n) ≤ w.gap (r.before M) (primary n)+w.z (r.middle M) (primary n)

theorem earlyLate27 (win : WWindowBounds n) (h : FullInput r w) :
    w.Xi (r.before M) ≤ -endCost (r.middle M) w + cutCost (r.middle M) w +
    beta n (align (cut n))*(w.gap (r.before M) (primary n)/d n) := by
  let D := r.whole M
  let X := r.middle M
  let B := r.before M
  let s := align (cut n)
  have hn := win.n3
  have sb : B ⊆ M := union_subset (filter_subset ..) (filter_subset ..)
  have dd : D ⊆ B := subset_union_right
  have valid (a : Bool) : s (endW n a) ≤ endW n a ∧ s (endW n a)%2=endW n a%2 := by
    have k := win.cuts a
    have l := win.last a
    dsimp only at k l
    exact (alignSpec (show cut n ≤ endW n a by omega)).2.2
  have first : headSum n s (normC w D) ≤ startSum n s (normK w D) :=
    sum_le_sum (fun a _ => fullCut _ _ _ _ (valid a).1 (valid a).2 (h.base a) (h.first a))
  have mono : startSum n s (normK w D) ≤ startSum n s (normK w B) := by
    apply sum_le_sum
    intro a _
    have j := (valid a).1.trans (show endW n a ≤ n by unfold endW; split <;> omega)
    exact div_le_div_of_nonneg_right (w.mono _ _ dd sb _ j) (layerPos j).le
  have before := outsideCompare win w D B (dd.trans sb) sb s
  have hi : 0 ≤ lateSum n s
      (arrow (fun i => normK w B i - normK w X i) (fun i => normC w B i - normC w X i)) := by
    apply sum_nonneg
    intro a _
    apply sum_nonneg
    intro j hj
    split
    · exact h.later a j hj
    · exact le_rfl
  rw [lateArrow _ _ _ valid,lateDifference] at hi
  have dlt : endSum n (fun i => normK w B i - normK w X i) =
      endSum n (normK w B)-endSum n (normK w X) := by unfold endSum; ring
  have st : startSum n s (fun i => normK w B i - normK w X i) =
      startSum n s (normK w B)-startSum n s (normK w X) := by unfold startSum; rw [sum_sub_distrib]
  rw [dlt,st,endNorm win,endNorm win] at hi
  have hd : 0 < d n := by unfold d; exact_mod_cast win.mass.1
  have a := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h.added hd.le) (betaNonneg n s)
  rw [add_div,mul_add] at a
  have cc : cutCost X w = startSum n s (normK w X)+lateSum n s (normC w X)+
      beta n s*(w.z X (primary n)/d n) := by rw [cutCost,mul_div_assoc]; rfl
  change w.Xi B ≤ -endCost X w+cutCost X w+beta n s*(w.gap B (primary n)/d n)
  have ht : w.T B=w.T X := h.height
  change beta n s*(w.gap D (primary n)/d n) ≤ beta n s*(w.gap B (primary n)/d n)+
    beta n s*(w.z X (primary n)/d n) at a
  rw [cc,Xi,endCost,ht]
  have sum := splitContact (n:=n) s (normC w B)
  rw [show (fun j => w.c B j/layer n j) = normC w B by rfl]
  simp only [add_div] at hi ⊢
  linarith only [sum,first,before,hi,mono,a]

end PermExit1P3
