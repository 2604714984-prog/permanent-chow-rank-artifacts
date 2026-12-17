module

public import PermExit1P1.TensorLength

@[expose] public section

open Finset Matrix Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace Perm86.P1

variable {N u v : ℕ} {l : ℝ}

def sliceForm (M : Index N v → Matrix (Index N u) (Index N u) ℂ)
    (z : Index N u → ℂ) (y : RealGroups N v × RealGroups N u) :=
  ∑ r, realTensor N v y.1 r * chaos (realTensor N u) (M r *ᵥ z) y.2

def sliceCost (N u v : ℕ) (l : ℝ) :=
  (4*√l)^(u+v) * (N:ℝ)^((v:ℝ)/2)

theorem sliceConditional (hl : 2 ≤ l) (x : Fin u → Bool) (r : Fin v → Bool)
    (M : Index N v → Matrix (Index N u) (Index N u) ℂ) (hm : ∀ i, contractive (M i))
    (z : Index N u → ℂ) :
    MeanCap ((groupLaw N r).prod (groupLaw N x)) (fun y => ‖sliceForm M z y‖^l)
      ((sliceCost N u v l)^l * (energy z)^(l/2)) := by
  have hr := groupsProb N r
  have hx := groupsProb N x
  have hl' : 0 < l := by linarith
  have hz : 0 ≤ energy z := sum_nonneg fun _ _ => sq_nonneg _
  have h := capBilinear hl (by positivity) (by positivity)
    (tensorMeasurable N v) (tensorMeasurable N u)
    (lawTensorCap N v r hl) (lawTensorCap N u x hl) (fun i => M i *ᵥ z)
  refine h.bound ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (sliceMomentSigns hl M hm z).1 (by positivity)) (by positivity)).trans ?_)
  unfold sliceCost
  rw [Real.mul_rpow (by positivity) hz,Real.mul_rpow (by positivity)
    (by positivity : 0 ≤ (N:ℝ)^((v:ℝ)/2)), ← Real.rpow_mul (Nat.cast_nonneg N),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg N),← Real.rpow_natCast_mul
    (by positivity : 0 ≤ 4*√l),mul_comm ((u+v:ℕ):ℝ) l,Real.rpow_mul_natCast
    (by positivity : 0 ≤ 4*√l),pow_add,show (v:ℝ)/2*l = v*(l/2) by ring]
  exact le_of_eq (by ring)

theorem sliceMoment (hn : 0 < N) (hl : 2 ≤ l) (x z : Fin u → Bool) (r : Fin v → Bool)
    (M : Index N v → Matrix (Index N u) (Index N u) ℂ) (hm : ∀ i, contractive (M i)) :
    let μ := (groupLaw N r).prod (groupLaw N x)
    (∀ a, (∑ i, energy (M i *ᵥ a)) ≤ (N:ℝ)^v * energy a ∧
      Integrable (fun y => ‖sliceForm M a y‖^l) μ ∧
      (∫ y, ‖sliceForm M a y‖^l ∂μ)^(1/l) ≤ sliceCost N u v l * √(energy a)) ∧
    MeanCap (μ.prod (groupLaw N z))
      (fun p => ‖sliceForm M (realTensor N u p.2) p.1‖^l)
      ((sliceCost N u v l * ((N:ℝ)+l)^((u:ℝ)/2))^l) ∧
    ∀ e, conditionalLp l M (signTensor N u e) ≤
      sliceCost N u v l * (N:ℝ)^((u:ℝ)/2) := by
  intro μ
  have hr := groupsProb N r
  have hx := groupsProb N x
  have hz := groupsProb N z
  have hl' : 0 < l := by linarith
  have hc : 0 ≤ sliceCost N u v l := by unfold sliceCost; positivity
  refine ⟨fun a => ?_, ?_,sliceRightSigns hl M hm⟩
  · have h := sliceConditional hl x r M hm a
    have ha : 0 ≤ energy a := sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨(sliceMomentSigns hl M hm a).1,h.1,?_⟩
    have e : (sliceCost N u v l)^l * (energy a)^(l/2) =
        (sliceCost N u v l * √(energy a))^l := by
      rw [Real.mul_rpow hc (by positivity), Real.sqrt_eq_rpow,← Real.rpow_mul ha]
      ring_nf
    refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h.2
      (by positivity : 0 ≤ 1/l)).trans ?_
    rw [e,one_div,Real.rpow_rpow_inv (by positivity) hl'.ne']
  · rw [Real.mul_rpow hc (by positivity)]
    exact capProduct (by unfold sliceForm chaos realTensor mulVec dotProduct; fun_prop)
      (fun _ => by positivity) (fun y => sliceConditional hl x r M hm (realTensor N u y))
      ((lengthTensorCap z hn hl).scale (by positivity))

end Perm86.P1
