module
public import PermExit1P1.Color

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N n D u v : ℕ} {l K δ : ℝ}

def colorFactor (u v : ℕ) : ℝ :=
  let d := 2*u+v
  (d:ℝ)^d / ((u.factorial:ℝ)^2 * v.factorial)

def recoveryCost (r : Fin (2*u+v) → Letter) :=
  (∑ b : Fin (2*u+v) → Bool, ‖∏ i, recoveryCoeff (r i) (b i)‖) * colorFactor u v

theorem part1_3 (hd : 0 < 2*u+v)
    (M : SquareMatrix N) (R : Fin N → SquareMatrix N) (A : (Fin N → Bool) → SquareMatrix N)
    (hk : 0 < K) (hm : ‖M‖ ≤ K) (hr : ∀ i, ‖R i‖ ≤ K)
    (h : RowModel D δ M R A) (hδ : 0 ≤ δ)
    (hn : 0 < N) (hN : N ≤ 2*n) (hl : 4 ≤ l) (hlog : log n ≤ l) :
    let d := 2*u+v
    let α := δ + √(l/N)
    let C := (1 + 2*exp 2)*K
    (∀ r : Fin (2*u+v) → Letter, recoveryCost (u := u) (v := v) r ≤
      (4:ℝ)^d*colorFactor u v) ∧
    (∀ w : Fin d ↪ Fin N, (∑ a, survives w a) / Fintype.card (Fin N → Fin d) =
      ((d:ℝ)^d)⁻¹) ∧
    FinMoment l (K*opCost N l) (fun e => ‖randomSum R e‖) ∧
    (∀ i, FinMoment l (C*α/N*(4*√l)) (fun e : (Fin N → Bool) × (Fin N → Bool) =>
      ‖(A e.1 *ᵥ signsVector e.2) i‖)) ∧
    FinMoment l (C*α/N*(16*exp 1*(√(√N)+√l))) (fun e : (Fin N → Bool) × (Fin N → Bool) =>
      fourNorm (A e.1 *ᵥ signsVector e.2)) := by
  intro d α C
  refine ⟨fun r => ?_,fun w => colorSurvival w hd,uniformNorm R hk hr hn hN hl hlog,
    rowEstimates hl A (rowModelBound hk hm hr h hδ hn hN hl hlog)⟩
  exact mul_le_mul_of_nonneg_right (symbolCost r) (by unfold colorFactor;positivity)

end Perm86.P1
