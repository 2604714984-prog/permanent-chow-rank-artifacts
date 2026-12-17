module

public import PermExit1P1.Coefficient
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N m : ℕ}

def height (y : Fin N → ℂ) (j : Fin N) : ℝ :=
  ‖y (Tuple.sortDesc (fun i => ‖y i‖) j)‖

theorem heightSum (y : Fin N → ℂ) :
    ∑ j, (height y j)^4 = ∑ i, ‖y i‖^4 :=
  Equiv.sum_comp (Tuple.sortDesc (fun i => ‖y i‖)) (fun i => ‖y i‖^4)

theorem topRows (y : Fin N → ℂ) (j : Fin N) :
    ∃ A : Slice N (j.val+1), ∀ i ∈ A.val, height y j ≤ ‖y i‖ := by
  let σ := Tuple.sortDesc (fun i => ‖y i‖)
  let A := (Iic j).image σ
  have ha : A.card = j.val+1 := by
    unfold A
    rw [card_image_of_injective _ σ.injective]
    simp
  refine ⟨⟨A,ha⟩,?_⟩
  intro i h
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  exact Tuple.antitone_sortDesc (fun i => ‖y i‖) (mem_Iic.mp hk)

abbrev Phase := Bool × Bool

def unitPhase (d : Phase) : ℂ := (signR d.1:ℂ) + (signR d.2:ℂ)*Complex.I

def direction (z : ℂ) : Phase := (decide (0 ≤ z.re),decide (0 ≤ z.im))

theorem phaseSize (d : Phase) : ‖unitPhase d‖^2 = 2 := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [Complex.sq_norm,Complex.normSq_apply,unitPhase,signR]

theorem phaseSupport (z : ℂ) : ‖z‖ ≤ (star (unitPhase (direction z))*z).re := by
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  have h (x : ℝ) : signR (decide (0 ≤ x))*x = |x| := by
    by_cases e : 0 ≤ x
    · simp [signR,e,abs_of_nonneg e]
    simp [signR,e,abs_of_neg (not_le.mp e)]
  simp [unitPhase,direction,Complex.mul_re,h]

def probe (A : Slice N m) (d : A.val → Phase) (i : Fin N) : ℂ :=
  if hi : i ∈ A.val then unitPhase (d ⟨i,hi⟩) else 0

theorem probeEnergy (A : Slice N m) (d : A.val → Phase) :
    energy (probe A d) = 2*m := by
  unfold energy
  rw [← sum_subset (subset_univ A.val)]
  · rw [sum_congr rfl (g := fun _ => (2:ℝ)) fun i hi => by rw [probe,dite_eq_left hi,phaseSize],
      sum_const,A.property,nsmul_eq_mul,mul_comm]
  intro i _ hi
  simp [probe,hi]

theorem probeWitness (y : Fin N → ℂ) (j : Fin N) :
    ∃ A : Slice N (j.val+1), ∃ d : A.val → Phase,
      ((j.val:ℝ)+1)*height y j ≤ ‖star (probe A d) ⬝ᵥ y‖ := by
  obtain ⟨A,hA⟩ := topRows y j
  let d (i : A.val) := direction (y i)
  refine ⟨A,d,le_trans ?_ (Complex.re_le_norm _)⟩
  rw [dotProduct,← sum_subset (subset_univ A.val)]
  · rw [show ∀ f : Fin N → ℂ, (∑ i ∈ A.val, f i).re = ∑ i ∈ A.val, (f i).re from
      fun f => map_sum Complex.reCLM f _]
    have he : (∑ _ ∈ A.val, height y j) = ((j.val:ℝ)+1)*height y j := by
      simp [A.property]
    rw [← he]
    refine sum_le_sum fun i hi => (hA i hi).trans ?_
    rw [Pi.star_apply,probe,dite_eq_left hi]
    exact phaseSupport _
  intro i _ hi
  simp [probe,hi]

end Perm86.P1
