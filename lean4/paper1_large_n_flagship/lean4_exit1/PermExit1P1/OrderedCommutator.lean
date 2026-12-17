module

public import PermExit1P1.ProductComm

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N D j : ℕ} {c : ℝ}

def operatorCost (D : ℕ) (c : ℝ) := normCost D c ^ 2 * (1+siteCost D)
def commutatorCost (D : ℕ) (c : ℝ) :=
  let B := operatorCost D c
  B + 1 + normCost D c ^ 2 * slotsCost D * cubicCost B

theorem initialCap (S : SpectralData N D j c) (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) :
    OperatorCap S.T (operatorCost D c) := by
  have he : 0 ≤ siteCost D := by unfold siteCost; positivity
  unfold operatorCost
  refine ⟨by positivity,fun x => ?_⟩
  have hx := energyNonneg x
  constructor
  · refine (S.Tenergy lo hi x).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (sq_nonneg _) (le_add_of_nonneg_right he)) hx
  · refine (S.siteBound lo hi x).trans ?_
    gcongr
    exact le_add_of_nonneg_left zero_le_one

theorem orderedCommutator (S : SpectralData N D j c)
    (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) :
    let C := commutatorCost D c
    0 < C ∧
    (∀ d : ℕ, ∀ M : LayerOp N d, contractive M → ∀ z,
      energy (reversal M *ᵥ z) ≤ ((3:ℝ)^d)^2 * energy z) ∧
    (∀ x, ∑ i, energy (comm S.T i *ᵥ x) ≤ C * energy x / N) ∧
    (∀ x, √(energy ((S.fullPull (cubic S.T) - S.U * cubic S.T) *ᵥ x)) ≤
      C/N * √(energy x)) := by
  intro C
  have hn : 0 < N := lt_of_lt_of_le S.degree.1 S.degree.2
  let B := operatorCost D c
  let L := normCost D c ^ 2 * slotsCost D * cubicCost B
  have ht := initialCap S lo hi
  have hb : 0 ≤ B := ht.1
  have hr := ht.cubicBound
  have hg : 0 ≤ cubicCost B := hr.1
  have hs := slotsNonneg D
  have hl : 0 ≤ L := by unfold L; positivity
  have hc : C = B + 1 + L := rfl
  have hp : 0 < C := by linarith
  refine ⟨hp,fun _ M h z => reverseSchur M h z,fun x => ?_,fun x => ?_⟩
  · have hx := energyNonneg x
    refine (ht.2 x).2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show B ≤ C by linarith) hx) (by positivity))
  · have hx := energyNonneg x
    have hf := hr.slots hn (show 3*D ≤ 2*N by omega) x
    rw [S.difference]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    refine (scaleSandwich S.Qᵀ (fun b => (raiseSet b.val)ᴴ)
      (SpectralData.bracket (cubic S.T)) S.coefficient.2.2.2 (fun _ => deleteEnergy _)
      x S.positiveConstants.2.2 (S.ratioBand lo hi).2 (by positivity) hf).trans ?_
    rw [mul_pow,Real.sq_sqrt hx,div_pow]
    have hh : L ≤ C^2 := by nlinarith [show 1 ≤ C by linarith]
    calc
      _ = L/(N:ℝ)^2 * energy x := by unfold L B; ring
      _ ≤ _ := by gcongr

end Perm86.P1
