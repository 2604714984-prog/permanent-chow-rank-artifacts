module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

open ProbabilityTheory MeasureTheory

theorem twoPoint (p t : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    p * exp (t * (1-p)) + (1-p) * exp (t * (0-p)) ≤ exp (t^2/8) := by
  let μ := bernoulliMeasure true false (⟨p,hp⟩ : unitInterval)
  let X : Bool → ℝ := fun b => if b then 1 else 0
  have hm : AEMeasurable X μ := (measurable_of_finite X).aemeasurable
  have hb : ∀ᵐ b ∂μ, X b ∈ Set.Icc (0:ℝ) 1 :=
    Filter.Eventually.of_forall fun b => by cases b <;> simp [X]
  have h := (hasSubgaussianMGF_of_mem_Icc hm hb).mgf_le t
  have he : ∫ b, X b ∂μ = p := by
    unfold μ
    rw [integral_bernoulliMeasure]
    simp [X]
  rw [mgf, he] at h
  unfold μ at h
  rw [integral_bernoulliMeasure] at h
  norm_num [X, Real.norm_eq_abs] at h
  convert h using 1 <;> ring_nf
