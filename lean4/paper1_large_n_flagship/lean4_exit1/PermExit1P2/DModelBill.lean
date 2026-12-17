module

public import PermExit1P2.DModelFees
public import PermExit1P1.Price

@[expose] public section
noncomputable section
namespace Perm86.P2.Bill
open Real Filter
variable {n N j l : ℕ} {M C v τ y : ℝ}

theorem rate (hn : 1 ≤ n) (hN : (n:ℝ)/2 ≤ N)
    (hj : |(j:ℝ)-N/2| ≤ 16*power n 3 4) (hm : 0 < M) (t : 1 ≤ log n)
    (h : (l:ℝ) ≤ M*√n*log n) :
    let z := if (l:ℝ) ≤ power n 1 4 then 1 else √(log n)
    P1.alpha N j l ≤ (M+36)*(z/power n 1 4) := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have q : 0 < power n 1 4 := by unfold power;positivity
  have a := shift hn hN hj
  unfold P1.alpha P1.beta
  dsimp only
  split
  next e =>
    apply (add_le_add a (smallRoot hn hN e).1).trans
    rw [← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) q.le
  apply (add_le_add a (largeRoot hn hN hm t h).1).trans
  rw [← add_div,← mul_div_assoc]
  have g : 1 ≤ √(log n) := Real.le_sqrt_of_sq_le (by linarith)
  exact div_le_div_of_nonneg_right (by linarith) q.le

theorem firstCost (hn : 1 ≤ n) (hN : (n:ℝ)/2 ≤ N)
    (hj : |(j:ℝ)-N/2| ≤ 16*power n 3 4) (hm : 0 < M) (t : 1 ≤ log n)
    (hl : 4 < l) (h : (l:ℝ) ≤ M*√n*log n)
    (hv : 0 ≤ v) (ht : 0 ≤ τ) (hy : 0 < y) (u : y ≤ 1) (ho : momentOrder n y ≤ l) :
    P1.alpha N j l * P1.beta N l ^ 2 * v^(1-1/(l:ℝ)) ≤
      2*(M+36)*exp (3/2)*fee n l y v τ := by
  let z := if (l:ℝ) ≤ power n 1 4 then (1:ℝ) else √(log n)
  have g : 0 ≤ z := by unfold z;split <;> positivity
  have a : 0 ≤ (M+36)*(z/power n 1 4) := by unfold power;positivity
  have b : z/power n 1 4*((l:ℝ)/n)*(v+y) ≤ fee n l y v τ := by
    unfold z
    split
    next e => exact (smallFee hn e hv ht hy).1
    next e => exact (largeFee hn e t hv ht hy).1
  have c : P1.beta N l^2 ≤ 2*((l:ℝ)/n) := square hn hN l
  have d := mul_le_mul (rate hn hN hj hm t h) c (sq_nonneg _) a
  apply (mul_le_mul d (row hn hl ho hv hy u) (by positivity) (mul_nonneg a (by positivity))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*(M+36)*exp (3/2)))
  change (M+36)*(z/power n 1 4)*(2*((l:ℝ)/n))*(exp (3/2)*(v+y)) ≤ _
  exact le_of_eq (by ring)

theorem exchange (hn : 1 ≤ n) (hN : (n:ℝ)/2 ≤ N)
    (hj : |(j:ℝ)-N/2| ≤ 16*power n 3 4) (hm : 0 < M) (t : 1 ≤ log n)
    (hl : 4 < l) (h : (l:ℝ) ≤ M*√n*log n)
    (hv : 0 ≤ v) (ht : 0 ≤ τ) (hy : 0 < y) (u : y ≤ 1) (ho : momentOrder n y ≤ l) :
    P1.alpha N j l * P1.twoScales N l v τ ≤
      2*(M+36)*(M+3)*exp (3/2)*fee n l y v τ := by
  have p := rate hn hN hj hm t h
  dsimp only at p
  by_cases e : (l:ℝ) ≤ power n 1 4
  · rw [ite_eq_left e] at p
    have b := mul_le_mul_of_nonneg_left (Link.rowBound hn ht hy u l hl ho)
      (Real.sqrt_nonneg (l:ℝ))
    have d : P1.twoScales N l v τ ≤ √l*(exp (3/2)*(τ+y/(n:ℝ)^3)) :=
      (min_le_left _ _).trans b
    have f := mul_le_mul p d (show 0 ≤ P1.twoScales N l v τ by unfold P1.twoScales;positivity)
      (by unfold power;positivity)
    have k : 0 ≤ fee n l y v τ := by
      obtain ⟨x,z⟩ := nonneg hn l
      unfold fee;positivity
    calc
      _ ≤ _ := f
      _ = (M+36)*exp (3/2)*(1/power n 1 4*√l*(τ+y/(n:ℝ)^3)) := by ring
      _ ≤ (M+36)*exp (3/2)*fee n l y v τ :=
        mul_le_mul_of_nonneg_left (smallFee hn e hv ht hy).2 (by positivity)
      _ ≤ _ := by
        nth_rw 1 [show (M+36)*exp (3/2) = 1*(M+36)*exp (3/2) by ring]
        rw [mul_right_comm 2 (M+36)]
        gcongr
        nlinarith
  rw [ite_eq_right e] at p
  have b : 1+√l/√(√N) ≤ (M+3)*√(log n) := by
    have q := (largeRoot hn hN hm t h).2
    have r : 1 ≤ √(log n) := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have c := mul_le_mul b (joint hn hl ho hv ht hy u) (by positivity) (by positivity)
  have d : P1.twoScales N l v τ ≤ (M+3)*√(log n) *
      (2*exp (3/2)*power n 9 40*(τ/power n 1 20+(v+y)/power n 3 4)) := by
    apply (min_le_right _ _).trans
    rw [mul_assoc]
    exact c
  have f := mul_le_mul p d (show 0 ≤ P1.twoScales N l v τ by unfold P1.twoScales;positivity)
    (by unfold power;positivity)
  refine f.trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (largeFee hn e t hv ht hy).2
    (by positivity : 0 ≤ 2*(M+36)*(M+3)*exp (3/2)))
  exact le_of_eq (by ring)

theorem uniform (C M : ℝ) (hc : 0 ≤ C) (hm : 0 < M) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∀ N j l : ℕ, (n:ℝ)/2 ≤ N →
      |(j:ℝ)-N/2| ≤ 16*power n 3 4 → 4 < l → (l:ℝ) ≤ M*√n*log n →
      ∀ v τ y : ℝ, 0 ≤ v → 0 ≤ τ → 0 < y → y ≤ 1 → momentOrder n y ≤ l →
      P1.relativeError N j l C v τ ≤ R * fee n l y v τ := by
  let R := 2+2*(M+36)*exp (3/2)+2*(M+36)*(M+3)*exp (3/2)
  refine ⟨C*R+1,by unfold R;positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with n hn t N j l hN hj hl h v τ y hv ht hy u ho
  have a := base hn hN hv ht hy l
  have b := firstCost hn hN hj hm t hl h hv ht hy u ho
  have c := exchange hn hN hj hm t hl h hv ht hy u ho
  have q : 0 ≤ fee n l y v τ := by
    obtain ⟨x,z⟩ := nonneg hn l
    unfold fee;positivity
  unfold P1.relativeError
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add a b) c) hc).trans
  unfold R
  rw [← add_mul,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) q

end Perm86.P2.Bill
