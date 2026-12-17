module

public import PermExit1P3.Pad

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real Finset Book
variable {n : ℕ}

theorem gaussianStep (n u : ℕ) (hu : u < n/2) :
    layer n (n/2-(u+1)) ≤ layer n (n/2-u)*exp (-(2*(u:ℝ)+1)/n) := by
  let i := n/2-(u+1)
  have e : i+1=n/2-u := by unfold i; omega
  have a : layer n (i+1)*(i+1) = layer n i*((n:ℝ)-i) := by
    rw [← Nat.cast_sub (by unfold i; omega : i ≤ n)]
    unfold layer; exact_mod_cast Nat.choose_succ_right_eq n i
  have t : ((i:ℝ)+1)+2*u+1 ≤ (n:ℝ)-i := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (by unfold i; omega : i+1+2*u+1+i ≤ n)
  have p : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have q : (0:ℝ) < (n:ℝ)-i := by linarith [Nat.cast_nonneg (α:=ℝ) u,Nat.cast_nonneg (α:=ℝ) i]
  have k : ((i:ℝ)+1)/((n:ℝ)-i) ≤ -(2*(u:ℝ)+1)/n+1 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right t p.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (show 0 ≤ 2*(u:ℝ)+1 by positivity)]
  rw [← e]
  apply le_trans _ (mul_le_mul_of_nonneg_left (k.trans (add_one_le_exp _)) (by unfold layer; positivity))
  rw [← mul_div_assoc,a,mul_div_cancel_right₀ _ q.ne']

theorem gaussian (n u : ℕ) (hu : u ≤ n/2) :
    layer n (n/2-u) ≤ d n * exp (-((u:ℝ)^2)/n) := by
  induction u with
  | zero => simp [d,layer,center]
  | succ u ih =>
    apply (gaussianStep n u hu).trans
    apply (mul_le_mul_of_nonneg_right (ih (by omega)) (exp_pos _).le).trans
    rw [mul_assoc,← exp_add,Nat.cast_succ]
    exact le_of_eq (by congr 2; ring)

theorem lowerLayer {j k : ℕ} (h : j ≤ k) (hk : k ≤ n/2) :
    layer n j ≤ layer n k := by
  unfold layer
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (by exact_mod_cast
      Nat.choose_le_succ_of_lt_half_left (show k < n/2 by omega))

theorem beforeBound (h : Tall n) {j : ℕ} (hj : j ≤ n/2) :
    beta n (align j) ≤ 8*n*layer n j/d n := by
  have c := h.window
  have hd : 0 < d n := by unfold d; exact_mod_cast c.mass.1
  have e := h.boards.each true
  have cp : d n ≤ 2*layer n (primary n) := by
    unfold d layer primary
    rw [c.ends]; exact_mod_cast e.mass.1
  have p : 0 < layer n (primary n) := by linarith
  have a (i : Bool) : (∑ k ∈ sources (endW n i),
      if k < align j (endW n i) then layer n k else 0) ≤ (n:ℝ)*layer n j := by
    have l : (sources (endW n i)).card ≤ n := by
      apply le_trans (card_filter_le ..)
      rw [card_range]
      unfold endW; split <;> omega
    apply le_trans (b:=∑ _k ∈ sources (endW n i), layer n j)
    · apply sum_le_sum
      intro k _
      split
      · apply lowerLayer _ hj
        unfold align at *
        omega
      · unfold layer; positivity
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by unfold layer; positivity)
  have k : massBefore n (align j) ≤ 2*(n:ℝ)*layer n j := by
    unfold massBefore
    rw [Fintype.sum_bool]
    linarith [a false,a true]
  have s : d n/(layer n (primary n))^2 ≤ 4/d n := by
    rw [div_le_div_iff₀ (by positivity) hd]
    nlinarith
  unfold beta
  calc
    _ ≤ (4/d n)*(2*n*layer n j) := mul_le_mul s k
      (by unfold massBefore; apply sum_nonneg; intro _ _; apply sum_nonneg; intro _ _; unfold layer; split <;> positivity)
      (by positivity)
    _ = _ := by ring

end PermExit1P3
