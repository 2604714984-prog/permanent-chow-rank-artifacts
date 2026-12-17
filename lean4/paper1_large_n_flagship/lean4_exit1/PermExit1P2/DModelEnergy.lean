module

public import PermExit1P2.DModelBill
public import PermExit1P2.MomentUse
public import PermExit1P2.MomOrder

@[expose] public section
noncomputable section
namespace Perm86.P2.Bill
open Real Filter
variable {n l : ℕ} {y v τ Δ : ℝ}

theorem orderEnergy (hn : 1 ≤ n) (t : 1 ≤ log n) (hy : 0 < y) (u : y ≤ 1)
    (hd : 0 ≤ Δ) (hl : (momentOrder n y:ℝ) ≤ n)
    (h : Tiny.entropyRate*log (1/y)*(y/n) ≤ Δ+y/n) :
    (momentOrder n y:ℝ)/n*(2*y+8*Δ) ≤
      (16+4/Tiny.entropyRate)*log n*(Δ+y/n) := by
  have nx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p : (0:ℝ) < n := by linarith
  have a := Tiny.entropyPositive.1
  have r : (momentOrder n y:ℝ) ≤ 4*log n + 2*log (1/y) := by
    have v := Nat.ceil_lt_add_one (Real.log_nonneg ((one_le_div hy).mpr (u.trans nx)))
    unfold momentOrder
    push_cast
    rw [Real.log_div p.ne' hy.ne'] at v ⊢
    rw [Real.log_div one_ne_zero hy.ne',Real.log_one]
    linarith
  have e : log (1/y)*(y/n) ≤ 1/Tiny.entropyRate*(Δ+y/n) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ a]
    linarith only [h]
  have s := mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ y/n)
  have q := mul_le_mul_of_nonneg_right ((div_le_one p).mpr hl) hd
  have g := le_mul_of_one_le_left hd t
  have b := le_mul_of_one_le_left (show 0 ≤ Δ+y/n by positivity) t
  have z := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1/Tiny.entropyRate)
  have w := mul_nonneg (show 0 ≤ log n by linarith) (show 0 ≤ y/n by positivity)
  simp only [div_eq_mul_inv] at s q e z w g ⊢
  linarith only [s,q,e,g,z,w,hd]

theorem payment (hn : 1 ≤ n) (t : 1 ≤ log n) (hy : 0 < y) (hd : 0 ≤ Δ) :
    let B := momentError n*(Δ+y/n)
    Δ/n ≤ B ∧ power n (-3) 40*Δ ≤ B ∧ power n (-1) 40*log n*Δ ≤ B ∧
      power n (-1) 4*(log n)^2*(Δ+y/n) ≤ B ∧ 0 ≤ B := by
  have nx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a : 0 ≤ log n := by linarith
  have b : 1/(n:ℝ) ≤ power n (-1) 20 := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le nx (by norm_num)
  have p : 0 ≤ power n (-1) 20 := by unfold power;positivity
  have q : 0 ≤ power n (-3) 40 := by unfold power;positivity
  have r : 0 ≤ power n (-1) 40*log n := by unfold power;positivity
  have s : 0 ≤ power n (-1) 4*(log n)^2 := by unfold power;positivity
  have u : 0 ≤ momentError n := by unfold momentError;linarith only [p,q,r,s]
  have e : Δ ≤ Δ+y/n := le_add_of_nonneg_right (by positivity)
  have k {z : ℝ} (w : z ≤ momentError n) :
      z*Δ ≤ momentError n*(Δ+y/n) := mul_le_mul w e hd u
  dsimp only
  refine ⟨?_,k (by unfold momentError;linarith only [p,r,s]),
    k (by unfold momentError;linarith only [p,q,s]),
    mul_le_mul_of_nonneg_right (by unfold momentError;linarith only [p,q,r]) (by positivity),
    by positivity⟩
  rw [div_eq_mul_one_div,mul_comm]
  exact k (b.trans (by unfold momentError;linarith only [q,r,s]))

theorem orderFee (hn : 1 ≤ n) (t : 1 ≤ log n) (hy : 0 < y) (u : y ≤ 1)
    (hd : 0 ≤ Δ) (hl : (momentOrder n y:ℝ) ≤ n)
    (h : Tiny.entropyRate*log (1/y)*(y/n) ≤ Δ+y/n) :
    power n (-1) 4*log n*((momentOrder n y:ℝ)/n)*(2*y+8*Δ) ≤
      (16+4/Tiny.entropyRate)*(momentError n*(Δ+y/n)) := by
  have p := Tiny.entropyPositive.1
  have q : 0 ≤ log n := by linarith
  have b := (payment hn t hy hd).2.2.2.1
  rw [mul_assoc (power n (-1) 4*log n)]
  refine (mul_le_mul_of_nonneg_left (orderEnergy hn t hy u hd hl h)
    (by unfold power;positivity : 0 ≤ power n (-1) 4*log n)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 16+4/Tiny.entropyRate))
  exact le_of_eq (by ring)

theorem largeV (hn : 1 ≤ n) (t : 1 ≤ log n) (hy : 0 < y) (hd : 0 ≤ Δ)
    (h : y ≤ 6/Tiny.entropyRate*power n 3 4*Δ) :
    power n (-1) 40*log n/power n 3 4*(2*y+8*Δ) ≤
      (8+12/Tiny.entropyRate)*(momentError n*(Δ+y/n)) := by
  have p := Tiny.entropyPositive.1
  have q : 0 ≤ log n := by linarith
  have b := (payment hn t hy hd).2.2.1
  have nx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have r : 1 ≤ power n 3 4 := Real.one_le_rpow nx (by norm_num)
  have pr : 0 < power n 3 4 := by linarith
  have s : 2*y+8*Δ ≤ (8+12/Tiny.entropyRate)*power n 3 4*Δ := by
    have z := le_mul_of_one_le_left hd r
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h,z]
  apply (mul_le_mul_of_nonneg_left s
    (by unfold power;positivity : 0 ≤ power n (-1) 40*log n/power n 3 4)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 8+12/Tiny.entropyRate))
  exact le_of_eq (by field_simp)

end Perm86.P2.Bill
