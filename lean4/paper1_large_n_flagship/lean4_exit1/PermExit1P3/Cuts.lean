module

public import PermExit1P3.Early

@[expose] public section
noncomputable section
namespace PermExit1P3

open Book Split44 Finset Transport
open scoped Classical
variable {ι : Type*} {n : ℕ} {M : Finset ι}

def headSum (n : ℕ) (start : ℕ → ℕ) (f : ℕ → ℝ) :=
  ∑ a : Bool, ∑ j ∈ sources (endW n a), if j < start (endW n a) then f j else 0
def lateSum (n : ℕ) (start : ℕ → ℕ) (f : ℕ → ℝ) :=
  ∑ a : Bool, ∑ j ∈ sources (endW n a), if start (endW n a) ≤ j then f j else 0
def startSum (n : ℕ) (start : ℕ → ℕ) (k : ℕ → ℝ) :=
  ∑ a : Bool, k (start (endW n a))
def endSum (n : ℕ) (k : ℕ → ℝ) := k (n/2)+k (endW n true)
def normC (w : Book n M) (E : Finset ι) (j : ℕ) := w.c E j/layer n j
def normK (w : Book n M) (E : Finset ι) (j : ℕ) := w.k E j/layer n j

theorem splitContact (start : ℕ → ℕ) (f : ℕ → ℝ) :
    headSum n start f + lateSum n start f = both n f := by
  unfold headSum lateSum
  rw [← sum_add_distrib]
  have e : (∑ a : Bool, armSum n a f) = both n f := by rw [Fintype.sum_bool,add_comm]; rfl
  rw [← e]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> split <;> first | omega | simp

theorem lateTelescope (start : ℕ → ℕ) (k c g : ℕ → ℝ)
    (valid : ∀ a, let l := endW n a
      start l ≤ l ∧ start l%2=l%2)
    (step : ∀ j, g j=k (j+2)-k j-c j) :
    lateSum n start g = endSum n k-startSum n start k-lateSum n start c := by
  have h (a) := armTelescope k c g (start (endW n a)) (endW n a)
    (valid a).1 (valid a).2 (fun j _ _ => step j)
  unfold lateSum endSum startSum
  rw [Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool,h,h,show endW n false=n/2 by rfl]
  ring

theorem lateDifference (start : ℕ → ℕ) (f g : ℕ → ℝ) :
    lateSum n start (fun j => f j-g j) = lateSum n start f-lateSum n start g := by
  unfold lateSum
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem outsideCompare (win : WWindowBounds n) (w : Book n M)
    (E F : Finset ι) (he : E ⊆ M) (hf : F ⊆ M) (start : ℕ → ℕ) :
    headSum n start (normC w F)-headSum n start (normC w E) ≤
      beta n start*(w.gap E (primary n)/d n) := by
  have hd : 0 < d n := by unfold d; exact_mod_cast win.mass.1
  have p : primary n ≤ n := by simp [primary,endW]; omega
  have e : beta n start*(w.gap E (primary n)/d n) =
      (w.gap E (primary n)/(layer n (primary n))^2)*massBefore n start := by
    unfold beta
    change d n / _ * _ * _ = _
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
    calc
      _ = (d n*(d n)⁻¹) * ((w.gap E (primary n)*((layer n (primary n))^2)⁻¹)*massBefore n start) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hd.ne',one_mul]
  rw [e]
  unfold headSum massBefore
  rw [← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro a _
  rw [← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro j hj
  split
  · have k := sourceLimit a j hj
    apply le_trans _ (w.normalizedGap E he k p)
    unfold normC gap
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_sub (w.contact F hf j (k.trans p)).2 le_rfl)
      (layerPos (k.trans p)).le
  · simp

theorem fullCut (l s : ℕ) (k c : ℕ → ℝ) (hs : s ≤ l) (hp : s%2=l%2)
    (base : k (l%2)=0) (shadow : ∀ j ∈ sources l, 0 ≤ k (j+2)-k j-c j) :
    (∑ j ∈ sources l, if j < s then c j else 0) ≤ k s := by
  let g := fun j => k (j+2)-k j-c j
  have b : l%2 ≤ l := Nat.mod_le .. 
  have h := armTelescope k c g (l%2) l b (by omega) (by intros; rfl)
  have t := armTelescope k c g s l hs hp (by intros; rfl)
  have a (f : ℕ → ℝ) : (∑ j ∈ sources l, if j < s then f j else 0) =
      (∑ j ∈ sources l, if l%2 ≤ j then f j else 0) -
        (∑ j ∈ sources l, if s ≤ j then f j else 0) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    have := (mem_filter.mp hj).2
    rw [ite_eq_left (by omega : l%2 ≤ j)]
    split <;> split <;> first | omega | ring
  have e : 0 ≤ ∑ j ∈ sources l, if j < s then g j else 0 :=
    sum_nonneg (fun i hi => by split; exact shadow i hi; exact le_rfl)
  rw [a,h,t,base] at e
  rw [a]
  linarith

end PermExit1P3
