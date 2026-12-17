module

public import PermExit1P1.ScalarLaw

@[expose] public section

open Finset Matrix Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace Perm86.P1

variable {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} {ν : Measure Γ} {f g : Ω → ℝ} {a b : ℝ}

def MeanCap (μ : Measure Ω) (f : Ω → ℝ) (a : ℝ) :=
  Integrable f μ ∧ (∫ w, f w ∂μ) ≤ a

theorem MeanCap.bound (h : MeanCap μ f a) (he : a ≤ b) : MeanCap μ f b :=
  ⟨h.1,h.2.trans he⟩

theorem MeanCap.down (h : MeanCap μ g a) (hm : Measurable f) (hp : ∀ w, 0 ≤ f w)
    (hl : ∀ w, f w ≤ g w) : MeanCap μ f a := by
  have hi := h.1.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall
    (fun w => by rw [Real.norm_of_nonneg (hp w)]; exact hl w))
  exact ⟨hi,(integral_mono hi h.1 hl).trans h.2⟩

theorem MeanCap.scale (h : MeanCap μ f a) (hb : 0 ≤ b) :
    MeanCap μ (fun w => b*f w) (b*a) := by
  refine ⟨h.1.const_mul b,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 hb

theorem MeanCap.plus (hf : MeanCap μ f a) (hg : MeanCap μ g b) :
    MeanCap μ (fun w => f w + g w) (a+b) := by
  refine ⟨hf.1.add hg.1,?_⟩
  rw [integral_add hf.1 hg.1]
  exact add_le_add hf.2 hg.2

theorem capSum {I : Type} [Fintype I] {f : I → Ω → ℝ} {b : I → ℝ}
    (h : ∀ i, MeanCap μ (f i) (b i)) : MeanCap μ (fun w => ∑ i, f i w) (∑ i, b i) := by
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1,?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  exact sum_le_sum fun i _ => (h i).2

theorem capProduct [SFinite μ] [SFinite ν] {F : Ω × Γ → ℝ} {B : Γ → ℝ}
    (hm : Measurable F) (hp : ∀ z, 0 ≤ F z)
    (hf : ∀ y, MeanCap μ (fun x => F (x,y)) (B y)) (hb : MeanCap ν B a) :
    MeanCap (μ.prod ν) F a := by
  have hh : MeanCap ν (fun y => ∫ x, F (x,y) ∂μ) a :=
    hb.down hm.stronglyMeasurable.integral_prod_left'.measurable
      (fun y => integral_nonneg fun x => hp _) (fun y => (hf y).2)
  have hi : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun y => (hf y).1,?_⟩
    simp only [Real.norm_of_nonneg (hp _)]
    exact hh.1
  exact ⟨hi,by rw [integral_prod_symm F hi]; exact hh.2⟩

end Perm86.P1
