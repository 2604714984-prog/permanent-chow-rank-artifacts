module

public import PermExit1P1.Normalize

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N D j : ℕ} {c : ℝ}

def sandwich (M : LayerOp N D) (G F : Slice N D → Op N) :=
  ∑ b, ∑ a, M b a • (G b * F a)

theorem sandwichEnergy (M : LayerOp N D) (G F : Slice N D → Op N) (hm : contractive M)
    (hg : ∀ b, contractive (G b)) (x : Board N → ℂ) :
    energy (sandwich M G F *ᵥ x) ≤ (N.choose D:ℝ) * ∑ a, energy (F a *ᵥ x) := by
  let y (a) := F a *ᵥ x
  have he : sandwich M G F *ᵥ x = ∑ b, G b *ᵥ stackApply M y b := by
    simp only [sandwich,stackApply,y,sum_mulVec,smul_mulVec,Matrix.mulVec_sum,
      mulVec_smul,mulVec_mulVec]
  rw [he]
  refine (energySum _ _).trans ?_
  rw [card_univ,sliceCard]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun b _ => hg b _).trans ?_) (by positivity)
  simpa only [one_mul] using stackBound M y (K := 1) (fun z => by rw [one_mul]; exact hm _)

theorem scaleSandwich (M : LayerOp N D) (G F : Slice N D → Op N) (hm : contractive M)
    (hg : ∀ b, contractive (G b)) (x : Board N → ℂ) {r K B : ℝ}
    (hr : 0 < r) (hk : (N.choose D:ℝ) ≤ K*r) (hb : 0 ≤ B)
    (hf : ∑ a, energy (F a *ᵥ x) ≤ (N.choose D:ℝ)*B) :
    energy (((r:ℂ)⁻¹ • sandwich M G F) *ᵥ x) ≤ K^2*B := by
  rw [smul_mulVec,energySmul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left (sandwichEnergy M G F hm hg x) (by positivity)).trans ?_
  have ha : 0 ≤ K*r := (Nat.cast_nonneg _).trans hk
  calc
    _ ≤ r⁻¹^2 * ((K*r) * (K*r*B)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hk (hf.trans (mul_le_mul_of_nonneg_right hk hb))
        (sum_nonneg fun _ _ => energyNonneg _) ha
    _ = _ := by field_simp

namespace SpectralData
variable (S : SpectralData N D j c)

theorem Tenergy (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (x : Board N → ℂ) :
    energy (S.T *ᵥ x) ≤ (normCost D c)^2 * energy x := by
  rw [S.expandT]
  refine scaleSandwich S.Q (fun a => raiseSet a.val) (fun b => (raiseSet b.val)ᴴ)
    S.coefficient.2.2.1 (fun _ => raiseEnergy _) x S.positiveConstants.2.1
    (S.ratioBand lo hi).1 (energyNonneg x) ?_
  simpa only [sum_const,card_univ,sliceCard,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun b _ => deleteEnergy (b : Slice N D).val x

def fullPull (R : Op N) : Op N :=
  (S.minus:ℂ)⁻¹ • ∑ ν, (S.A ν)ᴴ * R * S.A ν

def bracket (T : Op N) (a : Slice N D) : Op N :=
  T * raiseSet a.val - raiseSet a.val * T

theorem difference (R : Op N) :
    S.fullPull R - S.U*R =
      (S.minus:ℂ)⁻¹ • sandwich S.Qᵀ (fun b => (raiseSet b.val)ᴴ) (bracket R) := by
  have hp : S.fullPull R = (S.minus:ℂ)⁻¹ • ∑ a : Slice N D, ∑ b : Slice N D,
      S.Q a b • ((raiseSet b.val)ᴴ * R * raiseSet a.val) := by
    unfold fullPull A
    simp only [conjTranspose_sum,conjTranspose_smul,Finset.mul_sum,Finset.sum_mul,
      Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [Q,Matrix.mul_apply,Finset.sum_smul]
    simp [conjTranspose_apply]
  rw [hp,S.expandU,Matrix.smul_mul,← smul_sub,sandwich]
  simp only [Finset.sum_mul,Matrix.smul_mul,← sum_sub_distrib,← smul_sub,
    bracket,Matrix.mul_sub,Matrix.mul_assoc,transpose_apply]
  rw [sum_comm]

end SpectralData

end Perm86.P1
