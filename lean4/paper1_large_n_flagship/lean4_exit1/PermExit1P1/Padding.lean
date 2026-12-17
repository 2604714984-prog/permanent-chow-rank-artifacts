module

public import PermExit1P1.SliceLaw

@[expose] public section

open Finset Matrix Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace Perm86.P1

variable {I J K A B R : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] [Fintype R] [DecidableEq A] [DecidableEq B] [DecidableEq R]

def groupEmbedding {N u : ℕ} (n : Fin u → ℕ) (hn : ∀ i, n i ≤ N) :
    ((i : Fin u) → Fin (n i)) ↪ Index N u where
  toFun t i := (t i).castLE (hn i)
  inj' := by
    intro f g e
    exact funext fun i => Fin.ext (congrArg (@Fin.val N) (congrFun e i))

def coordinate (e : I ↪ A) : Matrix A I ℂ := .of fun a i => if a = e i then 1 else 0

omit [Fintype I] in
theorem coordinatePull (e : I ↪ A) (x : A → ℂ) : (coordinate e)ᴴ *ᵥ x = x ∘ e := by
  ext i
  simp [coordinate,mulVec,dotProduct,conjTranspose_apply]

omit [Fintype A] in
theorem coordinatePush (e : I ↪ A) (x : I → ℂ) (i : I) : (coordinate e *ᵥ x) (e i) = x i := by
  classical
  simp [coordinate,mulVec,dotProduct,e.injective.eq_iff]

theorem pushEnergy (e : I ↪ A) (x : I → ℂ) : energy (coordinate e *ᵥ x) = energy x := by
  classical
  unfold energy
  rw [← sum_subset (subset_univ (univ.image e)),sum_image e.injective.injOn]
  · simp only [coordinatePush]
  · intro a _ ha
    have h (i) : a ≠ e i := fun eq => ha (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)
    simp [coordinate,mulVec,dotProduct,h]

theorem pullEnergy (e : I ↪ A) (x : A → ℂ) : energy (x ∘ e) ≤ energy x := by
  classical
  unfold energy
  simp only [Function.comp_apply]
  rw [← sum_image (f := fun a => ‖x a‖^2) e.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem padContract (e : I ↪ A) (f : J ↪ B) (M : Matrix I J ℂ) (h : contractive M) :
    contractive (coordinate e * M * (coordinate f)ᴴ) := by
  intro x
  rw [← mulVec_mulVec,← mulVec_mulVec,coordinatePull,pushEnergy]
  exact (h _).trans (pullEnergy f x)

def padFamily (e : I ↪ A) (f : J ↪ B) (g : K ↪ R) (M : K → Matrix I J ℂ) (r : R) :=
  ∑ k, if r = g k then coordinate e * M k * (coordinate f)ᴴ else 0

omit [Fintype R] in
theorem padContraction (e : I ↪ A) (f : J ↪ B) (g : K ↪ R) (M : K → Matrix I J ℂ)
    (hm : ∀ k, contractive (M k)) (r : R) : contractive (padFamily e f g M r) := by
  classical
  by_cases h : ∃ k, r = g k
  · obtain ⟨k,rfl⟩ := h
    simpa [padFamily,g.injective.eq_iff] using padContract e f (M k) (hm k)
  push Not at h
  intro z
  simp only [padFamily,ite_eq_right (h _),sum_const_zero,zero_mulVec]
  simpa [energy] using (show 0 ≤ energy z from sum_nonneg fun _ _ => sq_nonneg _)

theorem padEquation (e : I ↪ A) (f : J ↪ B) (g : K ↪ R) (M : K → Matrix I J ℂ)
    (x : A → ℂ) (z : B → ℂ) (r : R → ℂ) :
    ∑ a, r a * (x ⬝ᵥ (padFamily e f g M a *ᵥ z)) =
      ∑ k, r (g k) * ((x ∘ e) ⬝ᵥ (M k *ᵥ (z ∘ f))) := by
  simp only [padFamily,sum_mulVec,dotProduct_sum,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single (g k)]
  · rw [ite_eq_left rfl,← mulVec_mulVec,← mulVec_mulVec,coordinatePull, dotProduct_mulVec]
    have h : x ᵥ* coordinate e = x ∘ e := by
      ext i
      simp [coordinate,vecMul,dotProduct]
    rw [h]
  · intro a _ ha
    simp [ha]
  · simp

end Perm86.P1
