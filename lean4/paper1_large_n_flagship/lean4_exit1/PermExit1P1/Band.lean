module

public import PermExit1P1.ZeroCost

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {n N j D : ℕ} {l w : ℝ}

def boundaryIndex (D : ℕ) (w : ℝ) := 1+24*D+⌈(24*w)^4⌉₊

theorem centralBand (hw : 0 < w) (hn : boundaryIndex D w ≤ n) (hN : (n:ℝ)/2 ≤ N)
    (hj : |(j:ℝ)-N/2| ≤ w*(n:ℝ)^(3/4:ℝ)) :
    0 < N ∧ N ≤ 3*j ∧ 3*(j+D) ≤ 2*N := by
  unfold boundaryIndex at hn
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd : 24*(D:ℝ) ≤ n := by exact_mod_cast (by omega : 24*D ≤ n)
  have hc : (24*w)^4 ≤ (n:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (by omega : ⌈(24*w)^4⌉₊ ≤ n))
  have hr := Real.rpow_le_rpow (by positivity) hc (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast_mul (by positivity),Nat.cast_ofNat,show (4:ℝ)*(1/4) = 1 by norm_num,
    Real.rpow_one] at hr
  have hu := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (n:ℝ)^(3/4:ℝ))
  rw [← Real.rpow_add hp,show (1:ℝ)/4+3/4=1 by norm_num,Real.rpow_one] at hu
  rw [abs_le] at hj
  exact ⟨by exact_mod_cast (by linarith : (0:ℝ) < N),
    by exact_mod_cast (by linarith : (N:ℝ) ≤ 3*j),
    by exact_mod_cast (by linarith : 3*((j:ℝ)+D) ≤ 2*N)⟩

theorem frameFactor (hn : 0 < N) (hN : N ≤ 2*n) (hl : 4 < l)
    (hlog : log n ≤ l) : ((N:ℝ)+1)^(1/l) ≤ exp 2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc : (N:ℝ)+1 ≤ 3*n := by exact_mod_cast (by omega : N+1 ≤ 3*n)
  have ht := (log_le_iff_le_exp hp).mp hlog
  have hu : 3 ≤ exp l := by linarith [add_one_le_exp l]
  have hv := hc.trans (mul_le_mul hu ht hp.le (exp_pos _).le)
  rw [← exp_add] at hv
  rw [Real.rpow_def_of_pos (by positivity),exp_le_exp,mul_one_div,div_le_iff₀ (by linarith)]
  linarith [(log_le_iff_le_exp (by positivity)).mpr hv]

end Perm86.P1
