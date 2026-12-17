module
public import PermExit1P1.ScaledRows

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N n : ℕ} {l K δ : ℝ}

abbrev SquareMatrix (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

theorem uniformNorm (M : Fin N → SquareMatrix N) (hk : 0 < K) (hm : ∀ i, ‖M i‖ ≤ K)
    (hn : 0 < N) (hN : N ≤ 2*n) (hl : 4 ≤ l) (hlog : log n ≤ l) :
    FinMoment l (K*opCost N l) (fun e => ‖randomSum M e‖) := by
  let P (i) := (K:ℂ)⁻¹ • M i
  have hp (i) : contractive (P i) := by
    rw [opContract]
    unfold P
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,
      inv_mul_le_iff₀ hk,mul_one]
    exact hm i
  have he (e) : ‖randomSum M e‖ = K * ‖randomSum P e‖ := by
    have hh : randomSum M e = (K:ℂ) • randomSum P e := by
      simp only [P,randomSum,Finset.smul_sum,smul_smul]
      refine sum_congr rfl fun i _ => ?_
      congr 1
      have : (K:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp
    rw [hh,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  simp only [he]
  exact scalarMoment (noncommMoment P hp hn hN hl hlog) hk.le

def rowFactor (K δ : ℝ) (N : ℕ) (l : ℝ) :=
  (1 + 2*exp 2)*K*(δ+√(l/N))/N

def RowModel (D : ℕ) (δ : ℝ) (M : SquareMatrix N) (R : Fin N → SquareMatrix N)
    (A : (Fin N → Bool) → SquareMatrix N) :=
  (∀ r, A r = (((δ/(N:ℝ):ℝ):ℂ)) • M) ∨
  (2 ≤ D ∧ ∀ r, A r = (((1/(N:ℝ)^2:ℝ):ℂ)) • randomSum R r)

theorem rowModelBound {D : ℕ} {M : SquareMatrix N} {R : Fin N → SquareMatrix N}
    {A : (Fin N → Bool) → SquareMatrix N} (hk : 0 < K) (hm : ‖M‖ ≤ K)
    (hr : ∀ i, ‖R i‖ ≤ K) (h : RowModel D δ M R A) (hδ : 0 ≤ δ)
    (hn : 0 < N) (hN : N ≤ 2*n) (hl : 4 ≤ l) (hlog : log n ≤ l) :
    FinMoment l (rowFactor K δ N l) (fun r => ‖A r‖) := by
  have hl' : 0 < l := by linarith
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  rcases h with h|⟨_,h⟩
  · have hc : δ/N*‖M‖ ≤ rowFactor K δ N l := by
      calc
        _ ≤ δ/N*K := by gcongr
        _ = 1*K*δ/N := by ring
        _ ≤ _ := by unfold rowFactor; gcongr <;> linarith [exp_pos 2,sqrt_nonneg (l/N)]
    simp only [h,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (by positivity : 0 ≤ δ/N)]
    exact FinMoment.weaken ⟨by positivity,fun _ => by positivity,
      by rw [sum_const,card_univ,nsmul_eq_mul]⟩ hl'.le hc
  simp only [h,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (by positivity : 0 ≤ 1/(N:ℝ)^2)]
  refine (scalarMoment (uniformNorm R hk hr hn hN hl hlog)
    (by positivity : 0 ≤ 1/(N:ℝ)^2)).weaken hl'.le ?_
  have hs : √((N:ℝ)*l) = N*√(l/N) := by
    rw [show (N:ℝ)*l = (N:ℝ)^2*(l/N) by field_simp,
      Real.sqrt_mul (sq_nonneg _),sqrt_sq hp.le]
  unfold opCost rowFactor
  rw [hs]
  calc
    _ = 2*exp 2*K*√(l/N)/N := by field_simp
    _ ≤ _ := by gcongr <;> linarith

end Perm86.P1
