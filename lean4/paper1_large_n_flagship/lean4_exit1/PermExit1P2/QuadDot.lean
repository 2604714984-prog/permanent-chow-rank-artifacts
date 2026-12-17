module

public import PermExit1P2.QuadMiddle

@[expose] public section
noncomputable section
namespace Perm86.P2.Quad
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {src : P2NumericInterface} {e : EndPlan src}

variable {U : Flags n} {ξ : Fin n → ℝ} {J : Space K n 2} {I : Finset (Edge n)}

theorem strictWeight (v : ranks J U e) (g : greedy J U ξ I)
    (hu : 0 < (U.card:ℝ)) (s : 0 ≤ ∑ i ∈ U, ξ i)
    (z : ∑ i ∈ U, max (ξ i) 0 = (U.card:ℝ)) :
    e.quadratic.γ*U.card^2 < ∑ A ∈ I, weight ξ A := by
  have dp := cutPositive e
  rcases sizeAlternative _ dp z with h|h
  · let S := heavy U ξ e.quadratic.cut
    have l : ∀ i ∈ S, 0 ≤ ξ i/2 := by
      intro i hi
      linarith [(mem_filter.mp hi).2]
    have a := tailCompare S I (fun i => ξ i/2) (weight ξ) (e.quadratic.c₃*U.card/4)
      0 le_rfl l (heavyCounts v g s z)
    have b : ∑ A ∈ I, max (weight ξ A) 0 = ∑ A ∈ I, weight ξ A :=
      sum_congr rfl fun A ha => max_eq_left (g.2.2.1 A ha).le
    have u : ∑ i ∈ S, ξ i/2 = (∑ i ∈ S, ξ i)/2 := by simp only [div_eq_mul_inv,sum_mul]
    simp only [sub_zero,u,b] at a
    have c := (lt_min_iff.mp e.interior.2.2.2).1
    have hd := cThreePos e
    change (U.card:ℝ)/2 ≤ ∑ i ∈ S, ξ i at h
    linarith only [mul_lt_mul_of_pos_right c (sq_pos_of_pos hu),a,
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ e.quadratic.c₃*U.card),
      show 0 ≤ e.quadratic.c₃*U.card^2 by positivity]
  exact middleWeight v g hu h

def deg (U : Flags n) (I : Finset (Edge n)) (i : U) : ℝ :=
  ∑ A ∈ I, if i.val ∈ A.val then 1 else 0

def hullSet (U : Flags n) (J : Space K n 2) :=
  deg U '' {I | I ⊆ inside U ∧ LinearIndepOn K (col J) (↑I : Set (Edge n))}

def target (J : Space K n 2) (U : Flags n) (γ : ℝ) :=
  (fun _ : U => γ*U.card) ∈ interior (convexHull ℝ (hullSet U J))

theorem pairing (h : I ⊆ inside U) (ξ : Fin n → ℝ) :
    scalarPair (fun i : U => ξ i) (deg U I) = ∑ A ∈ I, weight ξ A := by
  simp only [scalarPair,deg,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro A ha
  have m : A.val ⊆ U := (mem_filter.mp (h ha)).2
  have f : U.filter (fun i => i ∈ A.val) = A.val := by ext i;simp; exact fun u => m u
  rw [← attach_eq_univ, sum_attach U (fun i => if i ∈ A.val then ξ i else 0),← sum_filter,f]
  rfl

theorem positiveMass (v : U → ℝ) (hne : v ≠ 0) (ht : 0 ≤ ∑ i, v i) :
    0 < ∑ i, max (v i) 0 := by
  have le (i : U) : 0 ≤ max (v i) 0 := le_max_right _ _
  by_contra! h
  have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => le i)).mp
    (le_antisymm h (sum_nonneg fun i _ => le i))
  have hh (i : U) : v i ≤ 0 := (le_max_left _ _).trans_eq (hz i (mem_univ i))
  have he := (sum_eq_zero_iff_of_nonpos (s := univ) (fun i _ => hh i)).mp
    (le_antisymm (sum_nonpos fun i _ => hh i) ht)
  exact hne (funext fun i => he i (mem_univ _))

