import PermExit1P3.Width

/-! Equation (29). Retain the two endpoint contacts, including when the endpoints coincide. -/
noncomputable section
namespace PermExit1P3

open Book Split44 Finset Transport
open scoped Classical
variable {ι : Type*} {n : ℕ} {M : Finset ι} {r : Reads ι n} {ord : Split44 r M}
  {w : Book n M}

theorem width_both (win : WWindowBounds n) {X : Finset ι} (hx : X ⊆ M) (u : WidthInput X w) :
    cutCost X w+∑ i : Bool, w.c X (endW n i)/d n ≤
    X.card * (((G n:ℝ)+center n)*midCount n/(layer n (cut n))^2 +
      8*midCount n/layer n (cut n)+beta n (align (cut n))) := by
  let a := cut n
  let Q := X.card*midCount n/(layer n (cut n))^2
  have hp : 0 ≤ Q := by unfold Q midCount; positivity
  have hs : a ≤ n/2 := by unfold a cut; omega
  have hd : 0 < d n := by unfold d; exact_mod_cast win.mass.1
  have compare (j : ℕ) (hj : a ≤ j) (h : j ≤ n) : normC w X j ≤ Q*layer n j := by
    have k := (w.contactDelete X hx a j hj h).trans
      (div_le_div_of_nonneg_right u.atCut (sq_nonneg (layer n a)))
    have p := layerPos h
    apply le_trans _ (mul_le_mul_of_nonneg_right k p.le)
    unfold normC
    exact le_of_eq (by field_simp)
  have total : lateSum n (align a) (normC w X) ≤ Q*((G n:ℝ)-d n) := by
    have e : (G n:ℝ)-d n=∑ i : Bool, armSum n i (layer n) := by
      rw [Fintype.sum_bool,add_comm,← show both n (layer n)+d n=G n from win.mass.2.2,
        add_sub_cancel_right]; rfl
    rw [e,mul_sum]
    apply sum_le_sum
    intro i _
    unfold armSum
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    split
    · have h := Finset.mem_range.mp (mem_filter.mp hj).1
      apply compare
      · unfold align at *; omega
      · unfold endW at h; split at h <;> omega
    · exact mul_nonneg hp (by unfold layer; positivity)
  have c : (∑ i : Bool, w.c X (endW n i)/d n) ≤ Q*d n+Q*d n := by
    have bound (i : Bool) : w.c X (endW n i)/d n ≤ Q*d n := by
      have h := compare (endW n i) (by unfold endW; split <;> omega)
        (by unfold endW; split <;> omega)
      have e : layer n (endW n i) = d n := by
        cases i
        · rfl
        · simp [endW,layer,d,center,Nat.choose_symm (Nat.div_le_self n 2)]
      unfold normC at h
      rwa [e] at h
    rw [Fintype.sum_bool]
    exact add_le_add (bound true) (bound false)
  have b := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mpr u.slots)
    (betaNonneg n (align a))
  have s : cutCost X w = startSum n (align a) (normK w X)+lateSum n (align a) (normC w X)+
      beta n (align a)*(w.z X (primary n)/d n) := by rw [cutCost,mul_div_assoc]; rfl
  have adj : startSum n (align a) (normK w X) ≤ 8*X.card*midCount n/layer n (cut n) := by
    rw [startSum,Fintype.sum_bool]
    unfold a
    apply (add_le_add (u.adjacent true) (u.adjacent false)).trans_eq
    ring
  rw [s]
  calc
    _ ≤ 8*X.card*midCount n/layer n (cut n)+Q*((G n:ℝ)-d n)+
        beta n (align a)*X.card+(Q*d n+Q*d n) := add_le_add (add_le_add (add_le_add adj total) b) c
    _ ≤ 8*X.card*midCount n/layer n (cut n)+Q*((G n:ℝ)+d n)+
        beta n (align a)*X.card := by linarith
    _ = _ := by unfold Q a d; ring

end PermExit1P3
