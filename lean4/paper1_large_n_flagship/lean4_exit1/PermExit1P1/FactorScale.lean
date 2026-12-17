module
public import PermExit1P1.LowWords

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j u v s q m : ℕ} {c : ℝ}

def delta (N j : ℕ) := (|(j:ℝ)-N/2|+1)/N
def baseCost (D : ℕ) (c : ℝ) := 3^D*(1+zeroCost D D)/c
def gainCost (D : ℕ) (c : ℝ) :=
  2*baseCost D c + 3^D*(2*zeroCost D D/c + baseCost D c*(D*2))

theorem basePos (D : ℕ) (hc : 0 < c) : 0 < baseCost D c := by
  have := zeroCostNonneg D D
  unfold baseCost; positivity

theorem gainPos (D : ℕ) (hc : 0 < c) : 0 < gainCost D c := by
  have := zeroCostNonneg D D
  have := basePos D hc
  unfold gainCost; positivity

theorem centerPower (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (s : ℕ) :
    ‖x^s-y^s‖ ≤ s*‖x-y‖ := by
  induction s with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_succ,show x^i*x-y^i*y = (x^i-y^i)*x + y^i*(x-y) by ring,
      Nat.cast_succ,add_mul,one_mul]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans ih
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)

theorem centerNorm (hn : 0 < N) (hq : q ≤ N) (hb : N ≤ 3*q) :
    1 ≤ 3*‖(q:ℂ)/N‖ ∧ ‖(q:ℂ)/N‖ ≤ 1 := by
  have h : (0:ℝ) < N := by exact_mod_cast hn
  rw [norm_div,Complex.norm_natCast,Complex.norm_natCast,← mul_div_assoc,le_div_iff₀ h,
    div_le_iff₀ h,one_mul]
  exact ⟨by exact_mod_cast hb,by exact_mod_cast hq⟩

theorem clearCenter {a x : ℂ} (hx : 1 ≤ 3*‖x‖) (hs : s ≤ D) :
    ‖a‖ ≤ (3:ℝ)^D * ‖a*x^s‖ := by
  rw [norm_mul,norm_pow,mul_left_comm]
  exact le_mul_of_one_le_right (norm_nonneg _) ((one_le_pow₀ hx (n := s)).trans (by
    rw [mul_pow];gcongr; norm_num))

namespace SpectralData
variable (S : SpectralData N D j c)

def factorAt (q m s : ℕ) : ℂ :=
  ((S.total*(m.choose D:ℝ)/N.choose D:ℝ):ℂ)⁻¹ * ((q:ℂ)/N)^(D-s)

theorem factorApprox (hs : s ≤ D) (hb : N ≤ 3*(m-D)) (hq : q ≤ N)
    (hl : q ≤ m) (hu : m ≤ q+D) :
    ‖S.factorAt q m s*((q:ℂ)/N)^s*S.total - 1‖ ≤ zeroCost D D/N := by
  have ht := S.positiveConstants.1
  have hn : 0 < N := S.degree.1.trans S.degree.2
  have he : S.factorAt q m s*((q:ℂ)/N)^s*S.total = (scalarRatio N m q D:ℂ) := by
    rw [factorAt,mul_assoc _ (_ ^ (D-s)),← pow_add,Nat.sub_add_cancel hs,ratioBinom]
    push_cast
    have ht' : (S.total:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    field_simp
  rw [he,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact ratioClose hn S.degree.2 le_rfl hb hq hl hu

theorem factorNorm (hs : s ≤ D) (hb : N ≤ 3*(m-D)) (hq : q ≤ N)
    (hl : q ≤ m) (hu : m ≤ q+D) :
    ‖S.factorAt q m s‖*(N:ℝ)^D ≤ baseCost D c := by
  have ht := S.positiveConstants.1
  have hn : 0 < N := S.degree.1.trans S.degree.2
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hx := (centerNorm hn hq (by omega)).1
  have hc := S.positive
  have he := S.factorApprox hs hb hq hl hu
  have h : ‖S.factorAt q m s*((q:ℂ)/N)^s*(S.total:ℂ)‖ ≤ 1+zeroCost D D := by
    refine (norm_le_norm_sub_add _ 1).trans ?_
    rw [norm_one,add_comm]
    exact add_le_add le_rfl (he.trans (div_le_self (zeroCostNonneg ..) hp))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at h
  rw [baseCost,le_div_iff₀ hc,mul_assoc,mul_comm ((N:ℝ)^D)]
  calc
    _ ≤ (3^D * ‖S.factorAt q m s*((q:ℂ)/N)^s‖) * S.total :=
      mul_le_mul (clearCenter hx hs) S.density (by positivity) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; gcongr

theorem tZero (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (h : q = j ∨ q = j+D) :
    ‖S.tCoef q 0 0 * S.Q.trace - 1‖ ≤ zeroCost D D/N := by
  rw [S.trQ]
  change ‖S.factorAt q (j+D) 0 * (S.total:ℂ) - 1‖ ≤ _
  simpa only [pow_zero,mul_one] using
    S.factorApprox (s := 0) (m := j+D) (q := q) (by omega) (by omega)
      (by omega) (by omega) (by omega)

theorem tNorm (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (h : q = j ∨ q = j+D)
    (hs : u+v ≤ D) : ‖S.tCoef q u v‖*(N:ℝ)^D ≤ baseCost D c :=
  S.factorNorm (m := j+D) (q := q) hs (by omega) (by omega) (by omega) (by omega)

include S in
theorem reflectCenter : 1-(j:ℂ)/N = ((N-j:ℕ):ℂ)/N := by
  have hj := S.room
  have hn : 0 < N := S.degree.1.trans S.degree.2
  rw [Nat.cast_sub (by omega : j ≤ N)]
  have hp : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem reflected (u v : ℕ) :
    S.uCoef u v = (-1:ℂ)^v * S.factorAt (N-j) (N-j) (u+v) := by
  rw [uCoef,uFactor,S.reflectCenter,factorAt,minus]
  ring

end SpectralData

end Perm86.P1
