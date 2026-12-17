module

public import PermExit1P2.QuadDual
public import PermExit1P2.QuadFit

@[expose] public section
noncomputable section
namespace Perm86.P2.Quad
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {src : P2NumericInterface} {e : EndPlan src}

theorem tailCompare {α β : Type} (S : Finset α) (I : Finset β) (v : α → ℝ) (w : β → ℝ)
    (D : ℝ) (x : ℝ) (hx : 0 ≤ x) (lo : ∀ i ∈ S, x ≤ v i)
    (bound : ∀ t ≥ x, D*(S.filter (fun i => t ≤ v i)).card ≤
      ((I.filter (fun j => t < w j)).card:ℝ)) :
    D*(∑ i ∈ S, (v i-x)) ≤ ∑ j ∈ I, max (w j-x) 0 := by
  classical
  induction S using Finset.strongInductionOn generalizing x
  case _ S ih =>
    rcases eq_empty_or_nonempty S with rfl|h
    · simp only [sum_empty,mul_zero]
      exact sum_nonneg (fun _ _ => le_max_right _ _)
    obtain ⟨i,hi,m⟩ := exists_min_image S v h
    have p := lo i hi
    have a := ih _ (erase_ssubset hi) (v i) (hx.trans p) (fun j hj => m j (mem_of_mem_erase hj))
      (fun t ht => by
        have g := bound t (p.trans ht)
        by_cases d : 0 ≤ D
        · exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
            (card_le_card (filter_subset_filter _ (erase_subset i S)))) d) g
        exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge d) (by positivity)).trans (by positivity))
    rw [sum_erase_eq_sub hi,sub_self,sub_zero] at a
    have c := bound (v i) p
    rw [filter_true_of_mem m] at c
    have l : ∑ j ∈ I, ((if v i < w j then v i-x else 0)+max (w j-v i) 0) ≤
        ∑ j ∈ I, max (w j-x) 0 := by
      apply sum_le_sum
      intro j _
      split
      · next h => rw [max_eq_left (sub_nonneg.mpr h.le)]; exact le_trans (by linarith : _ ≤ w j-x) (le_max_left _ _)
      · next h =>
        rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),add_zero]
        exact le_max_right _ _
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at l
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at a ⊢
    linarith only [l,a,mul_le_mul_of_nonneg_right c (sub_nonneg.mpr p)]

def weight (ξ : Fin n → ℝ) (A : Edge n) := ∑ i ∈ A.val, ξ i

def greedy (J : Space K n 2) (U : Flags n) (ξ : Fin n → ℝ) (I : Finset (Edge n)) :=
  I ⊆ inside U ∧ LinearIndepOn K (col J) I ∧ (∀ A ∈ I, 0 < weight ξ A) ∧
    ∀ t ≥ (0:ℝ), rank J ((inside U).filter fun A => t < weight ξ A) =
      ((I.filter fun A => t < weight ξ A).card:ℝ)

theorem pick (J : Space K n 2) (U : Flags n) (ξ : Fin n → ℝ) : ∃ I, greedy J U ξ I := by
  obtain ⟨I,hi,li,h⟩ := selectLevels (K:=K) (col J) (weight ξ)
    ((inside U).filter fun A => 0 < weight ξ A)
  refine ⟨I,hi.trans (filter_subset _ _),li,fun _ ha => (mem_filter.mp (hi ha)).2,fun t ht => ?_⟩
  have a := h t
  rw [filter_filter] at a
  have he : ((inside U).filter fun A => 0 < weight ξ A ∧ t < weight ξ A) =
      ((inside U).filter fun A => t < weight ξ A) := by
    ext A
    simp only [mem_filter,and_iff_right_of_imp (fun l : t < weight ξ A => ht.trans_lt l)]
  rw [he] at a
  unfold rank dim
  let F := I.filter fun A => t < weight ξ A
  have iF : LinearIndepOn K (col J) (↑F : Set (Edge n)) := li.mono
    (show (↑F : Set (Edge n)) ⊆ (↑I : Set (Edge n)) from filter_subset _ _)
  change (finrank K (colSpan K (col J) ((inside U).filter fun A => t < weight ξ A)):ℝ) =
    F.card
  rw [← a,independentSize iF]

