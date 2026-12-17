module

public import PermExit1P1.TensorCap

@[expose] public section

open Finset Matrix Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace Perm86.P1

abbrev RealGroups (N d : ℕ) := Fin d → Fin N → ℝ

abbrev groupLaw (N : ℕ) {d : ℕ} (g : Fin d → Bool) :=
  Measure.pi (fun i => vectorLaw N (g i))

def realTensor (N d : ℕ) (e : RealGroups N d) (i : Index N d) : ℂ :=
  ∏ j, (e j (i j):ℂ)

theorem tensorMeasurable (N d : ℕ) : Measurable (realTensor N d) := by
  unfold realTensor
  fun_prop

theorem vectorProb (N : ℕ) (g : Bool) : IsProbabilityMeasure (vectorLaw N g) := by
  have := realProb g
  unfold vectorLaw
  infer_instance

theorem groupsProb (N : ℕ) {d : ℕ} (g : Fin d → Bool) :
    IsProbabilityMeasure (groupLaw N g) := by
  have hv : ∀ i, IsProbabilityMeasure (vectorLaw N (g i)) := fun i => vectorProb N (g i)
  unfold groupLaw
  infer_instance

theorem lawTensorCap (N d : ℕ) (g : Fin d → Bool) {l : ℝ} (hl : 2 ≤ l) :
    LawCap (groupLaw N g) l (((4*√l)^l)^d) (realTensor N d) := by
  induction d with
  | zero =>
    intro a
    have := groupsProb N g
    simp only [MeanCap,chaos,realTensor,energy,Fintype.sum_unique,Fintype.prod_empty,
      one_mul,pow_zero,← Real.rpow_natCast_mul (norm_nonneg _),Nat.cast_ofNat,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    simp
  | succ d ih =>
    intro a
    let b := fun i (j : Index N d) => a (Fin.cons i j)
    let g' (j : Fin d) := g j.succ
    have hv : ∀ i, IsProbabilityMeasure (vectorLaw N (g i)) := fun i => vectorProb N (g i)
    have hp := vectorProb N (g 0)
    have hq := groupsProb N g'
    have ht := capBilinear hl (by positivity) (by positivity)
      (by unfold realVector; fun_prop) (tensorMeasurable N d)
      (lawMoment (N := N) (g 0) hl) (ih g') b
    have he : energy a = ∑ i, energy (b i) := by
      unfold energy
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Fin N)), Fintype.sum_prod_type]
      rfl
    have eq (e : Fin N → ℝ) (t : RealGroups N d) :
        chaos (realTensor N (d+1)) a (Fin.cons e t) =
          ∑ i, realVector e i * chaos (realTensor N d) (b i) t := by
      unfold chaos
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Fin N)),Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold realTensor
      rw [Fin.prod_univ_succ]
      simp [Fin.consEquiv_apply,realVector,b,mul_assoc]
    have mt := (measurePreserving_piFinSuccAbove (fun i => vectorLaw N (g i)) 0).symm
    unfold MeanCap groupLaw
    rw [← mt.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _),
      ← mt.integral_comp',he,pow_succ']
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.insertNth_zero,Fin.zero_succAbove,Function.comp_def,Equiv.coe_fn_mk,cast_eq,eq]
    exact ht

end Perm86.P1
