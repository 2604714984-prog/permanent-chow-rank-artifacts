module

public import PermExit1P2.DOutAtom

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical

universe u
variable {K : Type u} [Field K] {n s : ℕ} {L : Parent K n} {src : P2NumericInterface}

open Quad

variable {m d h x : ℕ} {z : EndPlan src}

theorem transferSums {α : Type} (S : Finset α) (p q v y mix rare : α → ℝ)
    (a b c stop : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ i ∈ S, 0 ≤ p i ∧ 0 ≤ q i ∧ q i ≤ 2*p i)
    (hp : ∑ i ∈ S, p i = 1)
    (cost : ∀ i ∈ S, 0 ≤ a*min (v i) (1-v i)+b+c*mix i+(stop+rare i))
    (localCmp : ∀ i ∈ S, v i ≤ y i+(a*min (v i) (1-v i)+b+c*mix i)+(stop+rare i))
    {M : ℝ} (mean : ∑ i ∈ S, p i*mix i ≤ 2*M) :
    let x := ∑ i ∈ S, p i*v i
    (∑ i ∈ S, q i*v i) - (2*a*min x (1-x)+2*b+4*c*M) -
      2*(stop+∑ i ∈ S, p i*rare i) ≤ ∑ i ∈ S, q i*y i := by
  intro x
  let u := fun i => min (v i) (1-v i)
  have lo : ∑ i ∈ S, p i*u i ≤ min x (1-x) := by
    apply le_min
    · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_left _ _) (h i hi).1
    apply le_trans (b:=∑ i ∈ S, p i*(1-v i))
    · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_right _ _) (h i hi).1
    simp only [mul_sub,mul_one,sum_sub_distrib,hp,x,le_refl]
  have pay (i : α) (hi : i ∈ S) :
      q i*v i ≤ q i*y i + (2*a*(p i*u i)+2*b*p i+2*c*(p i*mix i)+
        2*stop*p i+2*(p i*rare i)) := by
    have g := mul_le_mul_of_nonneg_left (localCmp i hi) (h i hi).2.1
    have f := mul_le_mul_of_nonneg_right (h i hi).2.2 (cost i hi)
    unfold u
    linarith only [g,f]
  have t := sum_le_sum pay
  simp only [sum_add_distrib,← mul_sum,hp,mul_one] at t
  linarith only [t,mul_le_mul_of_nonneg_left lo ha,mul_le_mul_of_nonneg_left mean hc]
