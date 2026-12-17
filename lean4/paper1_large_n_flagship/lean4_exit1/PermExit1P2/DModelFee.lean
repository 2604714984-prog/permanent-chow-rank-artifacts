module

public import PermExit1P2.MomentRow

@[expose] public section
noncomputable section
namespace Perm86.P2.Bill
open Real

variable {n l : ℕ} {y v τ : ℝ}

def costV (n l : ℕ) :=
  if (l:ℝ) ≤ power n 1 4 then 1/(n:ℝ) else
    1/(n:ℝ) + power n (-1) 40*log n / power n 3 4 + power n (-1) 4*log n*((l:ℝ)/n)

def costT (n l : ℕ) :=
  if (l:ℝ) ≤ power n 1 4 then power n (-3) 40 / power n 1 20 else
    power n (-1) 40*log n / power n 1 20

def fee (n l : ℕ) (y v τ : ℝ) := costV n l*(v+y) + costT n l*τ

theorem nonneg (hn : 1 ≤ n) (l : ℕ) : 0 ≤ costV n l ∧ 0 ≤ costT n l := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have g := Real.log_nonneg h
  unfold costV costT power
  split_ifs <;> constructor <;> positivity

theorem row (hn : 1 ≤ n) (hl : 4 < l) (ho : momentOrder n y ≤ l)
    (hv : 0 ≤ v) (hy : 0 < y) (u : y ≤ 1) :
    v^((1:ℝ)-1/(l:ℝ)) ≤ exp (3/2)*(v+y) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply (Link.rowBound hn hv hy u l hl ho).trans
  have e : y/(n:ℝ)^3 ≤ y :=
    div_le_self hy.le (one_le_pow₀ h)
  gcongr

theorem quarter (hn : 1 ≤ n) (hl : 4 < l) (ho : momentOrder n y ≤ l)
    (hv : 0 ≤ v) (hy : 0 < y) (u : y ≤ 1) :
    v^((1:ℝ)/4-1/(l:ℝ)) ≤ 2*exp (3/2)*(v+y)^(1/4:ℝ) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  let z := v+y/(n:ℝ)^3
  have hz : 0 < z := by unfold z;positivity
  have e : z ≤ v+y := add_le_add le_rfl (div_le_self hy.le (one_le_pow₀ h))
  have a : (4:ℝ) < l := by exact_mod_cast hl
  have b : 0 ≤ (1:ℝ)/4-1/l := sub_nonneg.mpr
    (one_div_le_one_div_of_le (by norm_num) a.le)
  have c := Link.rowBound hn hz.le hy u l hl ho
  have g : z^((1:ℝ)/4-1/(l:ℝ)) ≤ 2*exp (3/2)*z^(1/4:ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < z^(3/4:ℝ))
    rw [← Real.rpow_add hz, mul_assoc (2*exp (3/2)),← Real.rpow_add hz,
      show (1:ℝ)/4+3/4=1 by norm_num, Real.rpow_one,
      show (1:ℝ)/4-1/l+3/4=1-1/l by ring]
    unfold z at *
    linarith only [c,mul_nonneg (Real.exp_pos (3/2)).le hv]
  have k : v ≤ z := le_add_of_nonneg_right (by positivity)
  exact (Real.rpow_le_rpow hv k b).trans (g.trans (by gcongr))

theorem joint (hn : 1 ≤ n) (hl : 4 < l) (ho : momentOrder n y ≤ l)
    (hv : 0 ≤ v) (ht : 0 ≤ τ) (hy : 0 < y) (u : y ≤ 1) :
    τ^(3/4:ℝ)*v^((1:ℝ)/4-1/(l:ℝ)) ≤
      2*exp (3/2)*power n 9 40*(τ/power n 1 20+(v+y)/power n 3 4) := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  let S := τ/power n 1 20+(v+y)/power n 3 4
  have ps : 0 < S := by unfold S power;positivity
  have a : τ ≤ power n 1 20*S :=
    (div_le_iff₀' (by unfold power;positivity)).mp (le_add_of_nonneg_right (by unfold power;positivity))
  have b : v+y ≤ power n 3 4*S :=
    (div_le_iff₀' (by unfold power;positivity)).mp (le_add_of_nonneg_left (by unfold power;positivity))
  have h : (power n 1 20*S)^(3/4:ℝ)*(power n 3 4*S)^(1/4:ℝ) = power n 9 40*S := by
    unfold power
    rw [Real.mul_rpow (by positivity) ps.le,Real.mul_rpow (by positivity) ps.le,
      mul_mul_mul_comm, ← Real.rpow_mul pn.le,← Real.rpow_mul pn.le,← Real.rpow_add pn,
      ← Real.rpow_add ps,show (3:ℝ)/4+1/4=1 by norm_num,Real.rpow_one]
    norm_num
  refine (mul_le_mul_of_nonneg_left (quarter hn hl ho hv hy u) (by positivity)).trans ?_
  rw [mul_left_comm,mul_assoc (2*exp (3/2)),← h]
  gcongr
  unfold power;positivity

end Perm86.P2.Bill
