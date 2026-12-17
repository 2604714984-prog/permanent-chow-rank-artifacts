module

public import PermExit1P1.SquareLaw

@[expose] public section

open Finset Matrix Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace Perm86.P1

variable {N u : ℕ} {l : ℝ}

theorem tensorLength (e : RealGroups N u) :
    energy (realTensor N u e) = ∏ i, squares (e i) := by
  unfold energy realTensor squares
  rw [Fintype.prod_sum (fun i j => (e i j)^2)]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_prod,← prod_pow]
  simp

theorem lengthTensorCap (g : Fin u → Bool) (hn : 0 < N) (hl : 2 ≤ l) :
    MeanCap (groupLaw N g) (fun y => (energy (realTensor N u y))^(l/2))
      ((((N:ℝ)+l)^((u:ℝ)/2))^l) := by
  have hv : ∀ i, IsProbabilityMeasure (vectorLaw N (g i)) := fun i => vectorProb N (g i)
  have he (y : RealGroups N u) : (energy (realTensor N u y))^(l/2) =
      ∏ i, (squares (y i))^(l/2) := by
    rw [tensorLength]
    have hs (i) : 0 ≤ squares (y i) := sum_nonneg fun _ _ => sq_nonneg _
    induction (univ : Finset (Fin u)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi,prod_insert hi,Real.mul_rpow (hs i)
        (prod_nonneg fun j _ => hs j),ih]
  simp only [MeanCap,he, groupLaw]
  constructor
  · exact Integrable.fintype_prod (f := fun _ y => (squares y)^(l/2))
      (fun i => (lengthCap (g i) hn hl).1)
  rw [integral_fintype_prod_eq_prod (fun _ y => (squares y)^(l/2))]
  refine (prod_le_prod₀ (fun i _ => integral_nonneg fun y => rpow_nonneg
      (sum_nonneg fun _ _ => sq_nonneg _) _)
    (fun i _ => (lengthCap (g i) hn hl).2)).trans ?_
  have hl' : 0 < l := by linarith
  rw [prod_const,card_univ,Fintype.card_fin,← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul (by positivity), show l/2*u = (u:ℝ)/2*l by ring]

end Perm86.P1
