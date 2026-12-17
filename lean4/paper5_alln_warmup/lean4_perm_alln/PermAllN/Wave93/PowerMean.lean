module
public import PermAllN.Wave93.Cost

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

theorem scaled_bound {a b x y d k : ℕ} (hy : 0 < y)
    (hb : b^k ≤ d * y^k) (h : a*y ≤ b*x) :
    (a+b)^k ≤ d * (x+y)^k := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hy k)
  calc
    _ = ((a+b)*y)^k := (mul_pow ..).symm
    _ ≤ (b*(x+y))^k := Nat.pow_le_pow_left (by rw [add_mul,mul_add]; omega) k
    _ = b^k * (x+y)^k := mul_pow .. 
    _ ≤ d*y^k * (x+y)^k := Nat.mul_le_mul_right _ hb
    _ = _ := by ring

theorem merge_bound {a b x y d k : ℕ} (hk : k ≠ 0)
    (ha : a^k ≤ d * x^k) (hb : b^k ≤ d * y^k) :
    (a+b)^k ≤ d * (x+y)^k := by
  by_cases hx : x = 0
  · rw [hx,zero_pow hk,mul_zero] at ha
    have h : a = 0 := by by_contra hn; have := pow_pos (Nat.pos_of_ne_zero hn) k; omega
    simpa [hx,h] using hb
  by_cases hy : y = 0
  · rw [hy,zero_pow hk,mul_zero] at hb
    have h : b = 0 := by by_contra hn; have := pow_pos (Nat.pos_of_ne_zero hn) k; omega
    simpa [hy,h] using ha
  rcases le_total (a*y) (b*x) with h|h
  · exact scaled_bound (Nat.pos_of_ne_zero hy) hb h
  rw [add_comm a b,add_comm x y]
  exact scaled_bound (Nat.pos_of_ne_zero hx) ha h

theorem triangle_step {d x a b : ℕ} (hx : 0 < x) (ha : a ≤ x+d)
    (hb : b ≤ (d+1).choose 2) : a+b ≤ (x+d+1).choose 2 := by
  have h : (d+1).choose 2 ≤ (x+d).choose 2 :=
    Nat.choose_le_choose _ (by omega)
  rw [Nat.choose_succ_succ',Nat.choose_one_right,show 1+1=2 by rfl]
  omega

end PermAllN.Wave93
