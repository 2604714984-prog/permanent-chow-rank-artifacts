module

public import PermExit1P1.SpectralTrace

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N D m q k j : ℕ} {c : ℝ}

def zeroCost (D : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => 3*zeroCost D i + 6*D

theorem zeroCostNonneg (D k : ℕ) : 0 ≤ zeroCost D k := by
  induction k with
  | zero => simp [zeroCost]
  | succ k ih => rw [zeroCost]; positivity

def scalarRatio (N m q k : ℕ) : ℝ :=
  ((q:ℝ)/N)^k * N.descFactorial k / m.descFactorial k

theorem ratioClose (hn : 0 < N) (hd : D ≤ N) (hk : k ≤ D) (hb : N ≤ 3*(m-D))
    (hq : q ≤ N) (hl : q ≤ m) (hu : m ≤ q+D) :
    |scalarRatio N m q k - 1| ≤ zeroCost D k/N := by
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  induction k with
  | zero => simp [scalarRatio,zeroCost]
  | succ i ih =>
    have hD : i ≤ D := by omega
    have h1 : 0 < m-i := by omega
    have h2 : (0:ℝ) < m-i := sub_pos.mpr (by exact_mod_cast (by omega : i < m))
    have h3 : (N:ℝ) ≤ 3*((m:ℝ)-i) := by
      rw [mul_sub,le_sub_iff_add_le]
      exact_mod_cast (by omega : N+3*i ≤ 3*m)
    have h4 : (q:ℝ) ≤ N := by exact_mod_cast hq
    have h5 : (q:ℝ) ≤ m := by exact_mod_cast hl
    have h6 : (m:ℝ) ≤ q+D := by exact_mod_cast hu
    have h7 : (i:ℝ) ≤ D := by exact_mod_cast hD
    let a := (q:ℝ) * ((N:ℝ)-i) / (N*((m:ℝ)-i))
    have hiN : i ≤ N := by omega
    have hi' : (i:ℝ) ≤ N := by exact_mod_cast hiN
    have eq : scalarRatio N m q (i+1) = a * scalarRatio N m q i := by
      unfold scalarRatio a
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul,
        Nat.cast_sub hiN,Nat.cast_sub (by omega : i ≤ m),pow_succ]
      simp only [div_eq_mul_inv,mul_inv]
      ring
    have h0 : 0 ≤ a := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hi'))
      (mul_pos hN h2).le
    have ha : |a| ≤ 3 := by
      rw [abs_of_nonneg h0]
      unfold a
      rw [div_le_iff₀ (mul_pos hN h2)]
      nlinarith [mul_le_mul_of_nonneg_left h3 hN.le]
    have he : |a-1| ≤ 6*D/N := by
      unfold a
      rw [div_sub_one (mul_pos hN h2).ne',abs_div,abs_of_pos (mul_pos hN h2),
        div_le_div_iff₀ (mul_pos hN h2) hN]
      have hh : |(q:ℝ)*(N-i)-N*((m:ℝ)-i)| ≤ (N:ℝ)*D := by
        rw [abs_le]
        constructor <;> nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (D:ℝ)*N),
        mul_le_mul_of_nonneg_right hh hN.le, mul_nonneg (sq_nonneg (N:ℝ)) (Nat.cast_nonneg (α := ℝ) D)]
    rw [eq,show a*scalarRatio N m q i - 1 =
      a*(scalarRatio N m q i-1)+(a-1) by ring,zeroCost,add_div,mul_div_assoc]
    exact (abs_add_le ..).trans (add_le_add (by
      rw [abs_mul];exact mul_le_mul ha (ih hD) (abs_nonneg _) (by norm_num)) he)

theorem ratioBinom (N m q k : ℕ) :
    scalarRatio N m q k = ((q:ℝ)/N)^k * N.choose k / m.choose k := by
  rw [scalarRatio,Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul,mul_left_comm]
  exact mul_div_mul_left _ _ (by exact_mod_cast (Nat.factorial_pos k).ne')

namespace SpectralData
variable (S : SpectralData N D j c)

def exchangeZero :=
  S.zeroLetter (1-(j:ℂ)/N)/S.minus - S.zeroLetter ((j:ℂ)/N)/S.plus

theorem constantTerm (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) :
    ‖S.exchangeZero‖ ≤ 2*zeroCost D D/N ∧
      ‖S.zeroLetter (((j+D:ℕ):ℂ)/N)/S.plus-1‖ ≤ zeroCost D D/N := by
  have hd := S.degree.2
  have hn : 0 < N := by have := S.degree; omega
  have ht : S.total ≠ 0 := S.positiveConstants.1.ne'
  have h1 (m q : ℕ) : S.zeroLetter ((q:ℂ)/N) / ((S.total * (m.choose D:ℝ) / N.choose D:ℝ):ℂ) =
      (scalarRatio N m q D:ℂ) := by
    rw [S.zeroLetterEval,ratioBinom]
    have he : S.total*((q:ℝ)/N)^D/(S.total * (m.choose D:ℝ) / N.choose D) =
        ((q:ℝ)/N)^D*N.choose D / m.choose D := by
      rw [div_div_eq_mul_div, mul_assoc, mul_div_mul_left _ _ ht]
    simpa only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
      using congrArg Complex.ofReal he
  have h2 (m q : ℕ) (hb : N ≤ 3*(m-D)) (hq : q ≤ N) (hl : q ≤ m) (hu : m ≤ q+D) :
      ‖(scalarRatio N m q D:ℂ)-1‖ ≤ zeroCost D D/N := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact ratioClose hn hd le_rfl hb hq hl hu
  have hc : 1-(j:ℂ)/N = ((N-j:ℕ):ℂ)/N := by
    rw [Nat.cast_sub (by omega : j ≤ N)]
    have hp : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [exchangeZero,plus,minus,hc,h1,h1,h1]
  refine ⟨?_, h2 _ _ (by omega) (by omega) le_rfl (by omega)⟩
  rw [mul_div_assoc,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans
    (add_le_add (h2 _ _ (by omega) (by omega) le_rfl (by omega)) (by
      rw [norm_sub_rev];exact h2 _ _ (by omega) (by omega) (by omega) (by omega)))

end SpectralData

end Perm86.P1
