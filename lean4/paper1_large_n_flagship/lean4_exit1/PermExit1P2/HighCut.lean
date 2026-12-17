module

public import PermExit1P2.LayerIteration

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}
open Filter
open scoped Topology

namespace High

variable {n N t h d : ℕ} {C a c : ℝ}

theorem logRoom (C D : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, C*log n+D ≤ (n:ℝ)^r := by
  have f := (logMonomial 1 r hr).const_mul C
  have g := (logMonomial 0 r hr).const_mul D
  have e := f.add g
  simp only [mul_zero,add_zero] at e
  filter_upwards [e.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 1]
    with n hn h
  have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  simp only [Real.rpow_one,Real.rpow_zero,one_mul,Real.rpow_neg p.le] at hn
  rw [← mul_assoc,← add_mul,← div_eq_mul_inv] at hn
  exact ((div_lt_one (by positivity : 0 < (n:ℝ)^r)).mp hn).le

theorem shortCut (C : ℝ) (D : ℕ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ t h N, afterCut n t h N C →
      (t:ℝ)+h+D ≤ a*n := by
  filter_upwards [logRoom C D (by norm_num : (0:ℝ) < 19/20),
    sublinearRoom (C:=3) (by norm_num : (0:ℝ)<19/20) (by norm_num) ha]
    with n u v t h N y
  unfold afterCut power at y
  linarith only [u,v,y.1,y.2.1]

theorem oddBound (D cut : ℕ) (hd : oddDegree d)
    (hcut : 1/(cut:ℝ) < (etaZ:ℝ)/8) (r : afterCut n t h N C)
    (f : (t:ℝ)+h+D ≤ (etaZ:ℝ)/4*n) :
    ((t:ℝ)+h)*Nat.choose (n-1) (d-1)+
      ((N:ℝ)/cut+D)*Nat.choose (N-1) (d-1) ≤ (etaZ:ℝ)*n^d/2 := by
  have hn := r.2.2
  have eq : (n:ℝ)^d = (n:ℝ) * (n:ℝ)^(d-1) := by
    have hh : 1 ≤ d := by rcases hd with h|h <;> omega
    rw [← pow_succ', Nat.sub_add_cancel hh]
  have b : (N:ℝ)/cut ≤ (etaZ:ℝ)/8*n := by
    rw [div_eq_mul_one_div]
    rw [mul_comm ((etaZ:ℝ)/8)]
    exact mul_le_mul (by exact_mod_cast (show N ≤ n by omega)) hcut.le (by positivity)
      (by positivity)
  have p : (N-1).choose (d-1) ≤ n^(d-1) :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have q : (n-1).choose (d-1) ≤ n^(d-1) :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  apply (add_le_add (mul_le_mul_of_nonneg_left
    (show (Nat.choose (n-1) (d-1):ℝ) ≤ (n:ℝ)^(d-1) by exact_mod_cast q) (by positivity))
    (mul_le_mul_of_nonneg_left
    (show (Nat.choose (N-1) (d-1):ℝ) ≤ (n:ℝ)^(d-1) by exact_mod_cast p) (by positivity))).trans
  rw [← add_mul,eq,← mul_assoc,← div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [show (0:ℝ) ≤ ↑N/cut by positivity]

theorem internalBound (D : ℕ) (A : ℝ) (ha : 0 < A) (r : afterCut n t h N C)
    (u : (n:ℝ)/2 ≤ N) (f : (t:ℝ)+h+↑(D+1:ℕ) ≤ c^2/(512*(8*A)^2)*n)
    (z : ℝ) (hz : z ∈ Set.Icc ((N:ℝ)/(4*A)) N) :
    (c*z/8)^2/4-z-t*(n:ℝ)-D*N ≥ c^2*z^2/512 := by
  have eq := r.2.2
  have e : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have v := (div_le_iff₀ (by positivity : 0 < 4*A)).mp hz.1
  have g : (n:ℝ) ≤ 8*A*z := by linarith
  have y : (n:ℝ)^2 ≤ (8*A)^2*z^2 := by rw [← mul_pow];gcongr
  have b := mul_le_mul_of_nonneg_right f (Nat.cast_nonneg (α:=ℝ) n)
  rw [Nat.cast_add,Nat.cast_one] at b
  have m : ((t:ℝ)+h+(D+1:ℝ))*n ≤ c^2*z^2/512 := by
    apply b.trans
    rw [mul_assoc,← sq]
    apply (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ c^2/(512*(8*A)^2))).trans_eq
    field_simp
  linarith only [m,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) D),hz.2,e,
    (by positivity : (0:ℝ) ≤ h*(n:ℝ))]

