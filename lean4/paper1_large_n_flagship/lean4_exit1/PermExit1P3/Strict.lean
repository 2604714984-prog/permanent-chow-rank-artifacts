module

public import PermExit1P3.Account

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset
open scoped Classical
namespace Book
variable {ι : Type*} {n : ℕ} {M : Finset ι} (w : Book n M)

theorem layerPos {j : ℕ} (h : j ≤ n) : 0 < layer n j := by
  unfold layer; exact_mod_cast Nat.choose_pos h

theorem sourceLimit (a : Bool) (j : ℕ) (hj : j ∈ sources (endW n a)) :
    j ≤ primary n := by
  obtain ⟨h,k⟩ := mem_filter.mp hj
  have l := mem_range.mp h
  have u : j+2 ≤ endW n a := by omega
  unfold primary
  cases a <;> simp only [endW, Bool.false_eq_true,↓reduceIte] at u ⊢ <;> omega

theorem normalizedGap (E : Finset ι) (he : E ⊆ M) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    w.gap E i/layer n i ≤ w.gap E j/(layer n j)^2 * layer n i := by
  have a := layerPos (hij.trans hj)
  have b := layerPos hj
  have h := w.contactDelete E he i j hij hj
  have e (k : ℕ) (p : 0 < layer n k) :
      w.gap E k/(layer n k)^2 = 1-w.c E k/(layer n k)^2 := by
    unfold gap
    field_simp
  have f := mul_le_mul_of_nonneg_right
    (show w.gap E i/(layer n i)^2 ≤ w.gap E j/(layer n j)^2 by rw [e i a,e j b]; linarith) a.le
  convert f using 1
  field_simp

theorem sumGap (win : WWindowBounds n) (C : Finset ι) (hc : C ⊆ M) :
    w.remaining C ≤ ((G n:ℝ)-d n) * (w.gap C (primary n)/(layer n (primary n))^2) := by
  have p : primary n ≤ n := by simp [primary,endW]; omega
  let R := w.gap C (primary n)/(layer n (primary n))^2
  have a (i : Bool) : w.scalar C i ≤ R*armSum n i (layer n) := by
    unfold scalar armSum
    rw [mul_sum]
    exact sum_le_sum (fun j hj => w.normalizedGap C hc (sourceLimit i j hj) p)
  have m : (G n:ℝ)-d n=both n (layer n) := by linarith [show both n (layer n)+d n=G n from win.mass.2.2]
  rw [m,mul_comm,both,mul_add]
  exact add_le_add (a false) (a true)

theorem emptyGap (pair : w.Pairing) : w.remaining M = 0 := by
  have h (a : Bool) : w.scalar M a = 0 := by
    unfold scalar armSum
    apply sum_eq_zero
    intro j hj
    have k := sourceLimit a j hj
    have p : primary n ≤ n := by simp [primary,endW]; omega
    simp [gap,pair.fill j (k.trans p)]
  rw [remaining,h,h,add_zero]

structure TailInput (C V : Finset ι) : Prop where
  complement : Disjoint C V ∧ C ∪ V = M
  switch : w.gap C (primary n) ≤ w.c V (n/2+2)
  width : w.c V (cut n) ≤ V.card * ((Nat.pred (n/2+cut n)).choose (cut n) : ℝ)
  height : ∀ i ∈ V, w.H i ≤ d n/2

structure StrictTail (C V : Finset ι) : Prop where
  before : w.remaining C ≤ ((G n:ℝ)-d n)*(w.gap C (primary n)/(layer n (primary n))^2)
  after : ((G n:ℝ)-d n)*(w.gap C (primary n)/(layer n (primary n))^2) ≤
    ((G n:ℝ)-d n)*(w.c V (n/2+2)/(layer n (n/2+2))^2)
  bound : w.remaining C ≤ (TailCoeff n (center n):ℝ)*V.card
  strict : (TailCoeff n (center n):ℝ) < 1/2
  height : d n*V.card/2 ≤ w.T V
  empty : V = ∅ → w.remaining C = 0

theorem strictTail55 (c : Entropy28 n) (pair : w.Pairing) {C V : Finset ι} (a : w.TailInput C V) :
    w.StrictTail C V := by
  have win := c.boards.window
  have e := a.complement.2
  have hc := union_subset_iff.mp (le_of_eq e : C ∪ V ⊆ M)
  have hg : 0 ≤ (G n:ℝ)-d n := sub_nonneg.mpr (by unfold d; exact_mod_cast win.mass.2.1)
  have p := c.boards.main.2
  have k : n/2+2 ≤ n := by omega
  have eq : layer n (n/2+2) = layer n (primary n) := by
    unfold layer; rw [← p,Nat.choose_symm (by omega)]
  have ha := w.sumGap win C hc.1
  have hb := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right a.switch (sq_nonneg (layer n (primary n)))) hg
  rw [← eq] at hb
  have hb' := hb
  rw [eq] at hb'
  refine ⟨ha,by rw [eq]; exact hb',?_,by
    have h := (Rat.cast_lt (K:=ℝ)).mpr c.tail
    push_cast at h
    exact h,?_,?_⟩
  · have h := w.contactDelete V hc.2 (cut n) (n/2+2) (by unfold cut; omega) k
    have j := div_le_div_of_nonneg_right a.width (sq_nonneg (layer n (cut n)))
    rw [← eq] at ha
    apply (ha.trans hb).trans
    apply (mul_le_mul_of_nonneg_left (h.trans j) hg).trans_eq
    unfold TailCoeff layer d
    push_cast
    ring
  · have h := sum_le_sum (s := V) (f := fun _ => d n/2)
      (g := fun i => d n-w.H i) (fun i hi => by linarith [a.height i hi])
    rw [sum_const,nsmul_eq_mul] at h
    change _ ≤ ∑ i ∈ V, (d n-w.H i)
    linarith
  · intro hv
    rw [hv,union_empty] at e
    exact (congrArg w.remaining e).trans (w.emptyGap pair)

end Book
end PermExit1P3
