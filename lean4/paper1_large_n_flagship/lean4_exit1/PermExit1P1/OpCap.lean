module

public import PermExit1P1.Sandwich

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N : ℕ} {T R : Op N} {B C : ℝ}

theorem energyAdd (x y : Board N → ℂ) :
    energy (x+y) ≤ 2*(energy x + energy y) := by
  simpa [Fintype.sum_bool] using
    energySum univ (fun b : Bool => if b then x else y)

theorem energyNeg (x : Board N → ℂ) : energy (-x) = energy x := by simp [energy]

def OperatorCap (T : Op N) (C : ℝ) := 0 ≤ C ∧ ∀ x,
  energy (T *ᵥ x) ≤ C*energy x ∧ ∑ i, energy (comm T i *ᵥ x) ≤ C*energy x/N

theorem identityCap : OperatorCap (1 : Op N) 1 := by
  refine ⟨zero_le_one,fun x => ?_⟩
  simp only [comm,one_mul,mul_one,sub_self,one_mulVec,zero_mulVec,energyZero,sum_const_zero]
  exact ⟨le_rfl,div_nonneg (energyNonneg _) (by positivity)⟩

theorem OperatorCap.neg (h : OperatorCap T B) : OperatorCap (-T) B := by
  refine ⟨h.1,fun x => ?_⟩
  have he (i) : comm (-T) i = -comm T i := by
    rw [comm,comm,neg_mul,mul_neg,neg_sub_neg,neg_sub]
  simp only [he,neg_mulVec,energyNeg]
  exact h.2 x

theorem OperatorCap.add (h : OperatorCap T B) (g : OperatorCap R C) :
    OperatorCap (T+R) (2*(B+C)) := by
  have hb := h.1
  have hc := g.1
  refine ⟨by positivity,fun x => ?_⟩
  have he (i) : comm (T+R) i = comm T i + comm R i := by
    rw [comm,comm,comm,add_mul,mul_add]
    abel
  simp only [he,add_mulVec]
  constructor
  · rw [mul_assoc,add_mul]
    exact (energyAdd ..).trans (mul_le_mul_of_nonneg_left
      (add_le_add (h.2 x).1 (g.2 x).1) (by norm_num))
  refine (sum_le_sum fun _ _ => energyAdd ..).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib,mul_assoc,add_mul, mul_div_assoc,add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add (h.2 x).2 (g.2 x).2) (by norm_num)

theorem OperatorCap.mul (h : OperatorCap T B) (g : OperatorCap R C) :
    OperatorCap (T*R) (4*B*C) := by
  have hb := h.1
  have hc := g.1
  refine ⟨by positivity,fun x => ?_⟩
  have he (i) : comm (T*R) i = T * comm R i + comm T i * R := by
    rw [comm,comm,comm,mul_sub,sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  simp only [he,add_mulVec,← mulVec_mulVec]
  constructor
  · refine (h.2 _).1.trans ((mul_le_mul_of_nonneg_left (g.2 x).1 hb).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hb hc) (energyNonneg x)]
  refine (sum_le_sum fun _ _ => energyAdd ..).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib]
  have hh := sum_le_sum (s := univ) fun i _ => (h.2 (comm R i *ᵥ x)).1
  rw [← Finset.mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (hh.trans (mul_le_mul_of_nonneg_left (g.2 x).2 hb)) ((h.2 _).2.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (g.2 x).1 hb)
      (Nat.cast_nonneg N)))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact le_of_eq (by ring)

end Perm86.P1
