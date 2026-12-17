module
public import PermExit1P1.Dilation

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N n : ℕ} {l : ℝ}

theorem opEven {d : ℕ} (M : Fin N → Matrix (Fin N) (Fin N) ℂ) (hM : ∀ i, contractive (M i))
    (hn : 0 < N) (hd : 2 ≤ d) (he : Even d) :
    ∑ e, ‖randomSum M e‖^d ≤ (Fintype.card (Fin N → Bool):ℝ) *
      (4*N*(√((d:ℝ)*N))^d) := by
  have : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  refine le_trans (b := ∑ e, (randomSum (fun i => dilation (M i)) e ^ d).trace.re) ?_ ?_
  · refine sum_le_sum fun e _ => ?_
    rw [← dilationSum]
    refine (pow_le_pow_left₀ (norm_nonneg _) (dilationNorm _) _).trans (hermitianMoment ?_ he)
    simp [IsHermitian,dilation,fromBlocks_conjTranspose]
  · refine (evenTraceMoment _ (fun i => dilationContract (M i) (hM i)) hn hd he).trans
      (le_of_eq ?_)
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
    ring

def opCost (N : ℕ) (l : ℝ) := exp 2 * (2*√((N:ℝ)*l))

theorem noncommMoment (M : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (hM : ∀ i, contractive (M i)) (hn : 0 < N) (hN : N ≤ 2*n)
    (hl : 4 ≤ l) (hlog : log n ≤ l) :
    FinMoment l (opCost N l) (fun e => ‖randomSum M e‖) := by
  let d := 2*⌈l/2⌉₊
  have hl' : 0 < l := by linarith
  have hd : l ≤ (d:ℝ) := by
    unfold d
    push_cast
    linarith [Nat.le_ceil (l/2)]
  have hd' : 2 ≤ d := by exact_mod_cast (by linarith : (2:ℝ) ≤ d)
  have hu : (d:ℝ) ≤ 2*l := by
    unfold d
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ l/2 by positivity)]
  refine FinMoment.mono (p := (d:ℝ)) ⟨by unfold opCost;positivity,fun _ => norm_nonneg _,?_⟩ hl' hd
  simp only [Real.rpow_natCast]
  refine (opEven M hM hn hd' (even_two_mul _)).trans (mul_le_mul_of_nonneg_left ?_
    (Nat.cast_nonneg _))
  rw [opCost,mul_pow,← exp_nat_mul]
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hv : (N:ℝ) ≤ 2*n := by exact_mod_cast hN
  have h1 : 4*(N:ℝ) ≤ exp ((d:ℝ)*2) := by
    have e1 : 8 ≤ exp 4 := by
      rw [show (4:ℝ) = 2+2 by norm_num,exp_add]
      nlinarith [add_one_le_exp 2]
    have h2 := (log_le_iff_le_exp hp).mp hlog
    refine le_trans (b := exp 4 * exp l) ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_right e1 hp.le]
    rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have h2 : √((d:ℝ)*N) ≤ 2*√((N:ℝ)*l) := by
    rw [Real.sqrt_le_iff,sq,← mul_assoc]
    constructor
    · positivity
    rw [show 2*√((N:ℝ)*l) * 2 * √((N:ℝ)*l) = 4*(N:ℝ)*l by
      nlinarith [sq_sqrt (by positivity : 0 ≤ (N:ℝ)*l)]]
    nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg N)]
  gcongr

end Perm86.P1
