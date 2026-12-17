module
public import PermAllN.Wave93.Thin

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

theorem inner_choose {j : ℕ} (h : 0 < j) (hn : j < n) : n ≤ n.choose j := by
  have a (i : ℕ) (hi : 1 ≤ i) (hb : i ≤ n/2) : n ≤ n.choose i := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left hb)
  rcases le_or_gt j (n/2) with he|he
  · exact a _ h he
  rw [← Nat.choose_symm hn.le]
  exact a _ (by omega) (by omega)

variable [Fintype I] [LinearOrder I] {L : I → Parent K n} {w : I → K}

theorem mixed_local (P : Finset I) (hp : ∀ i ∈ P, Thin (L i))
    (hy : ∀ i ∉ P, n.choose 2 ≤ y (L i)) (j : ℕ) (hj : 2*j+2 ≤ n) :
    width L j * n.choose (j+2) ≤ finrank K (M L (j+2)) * n.choose j +
      P.card * n.choose (j+2) := by
  change finrank K (W L j) * _ ≤ _
  rw [← slice_sum (W L j),← slice_sum (M L (j+2)),sum_mul,sum_mul]
  have ht : P.card * n.choose (j+2) =
      ∑ i, if i ∈ P then n.choose (j+2) else 0 := by rw [← sum_filter]; simp
  rw [ht,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  next hi =>
    have he := (Submodule.finrank_mono (slice_actual L (univ.filter (· < i)) i j).2).trans
      (hp i hi j)
    apply le_trans (Nat.mul_le_mul_right _ he)
    rw [one_mul]; exact Nat.le_add_left _ _
  next hi =>
    rw [add_zero]
    have h := match_shadow hj (fun _ he => leader_size he) (fun _ he => leader_size he)
      (physical_cover L (univ.filter (· < i)) i j) (by
        have hsub : leaders (Y (L i)) ⊆ levels n 2 :=
          fun _ he => mem_powersetCard.mpr ⟨subset_univ _,leader_size he⟩
        rw [card_sdiff_of_subset hsub,levels_card,leaders_card,
          Nat.sub_eq_zero_of_le (show n.choose 2 ≤ finrank K (Y (L i)) from hy i hi)]
        exact Nat.zero_le _)
    rw [leaders_card,leaders_card] at h
    exact h

theorem mixed_step [CharZero K] (h : TrueTable w L) (P : Finset I) (hp : ∀ i ∈ P, Thin (L i))
    (hy : ∀ i ∉ P, n.choose 2 ≤ y (L i)) (j : ℕ) (hj : 2*j+2 ≤ n) :
    n * width L j * n.choose (j+2) ≤
      (n * finrank K (M L (j+2)) + P.card * n.choose (j+2)) * n.choose j := by
  by_cases he : j = 0
  · subst j
    rw [start_width h _ (by decide),Nat.choose_zero_right]
    simp only [one_pow,mul_one,zero_add]
    by_cases hs : ∃ i, i ∉ P
    · obtain ⟨i,hi⟩ := hs
      have hm : finrank K (Y (L i)) ≤ finrank K (M L 2) := by
        let f : Ambient K I n 2 →ₗ[K] Layer K (Fin n) 2 := LinearMap.proj i
        have hu : Y (L i) ≤ (M L 2).map f := by
          rintro _ ⟨D,rfl⟩
          exact ⟨_,⟨D,rfl⟩,rfl⟩
        exact (Submodule.finrank_mono hu).trans (Submodule.finrank_map_le _ _)
      exact (Nat.mul_le_mul_left _ ((hy i hi).trans hm)).trans (Nat.le_add_right ..)
    push Not at hs
    have he : P = univ := eq_univ_of_forall hs
    rw [he,card_univ]
    have a := (width_lower h 1).trans (width_cap L _)
    rw [Nat.choose_one_right,pow_two] at a
    exact (Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_right a (by omega))).trans
      (Nat.le_add_left _ _)
  have h₁ := inner_choose (Nat.pos_of_ne_zero he) (by omega : j < n)
  have h₂ := Nat.mul_le_mul_left n (mixed_local P hp hy j hj)
  rw [mul_add,← mul_assoc,← mul_assoc n (finrank K _)] at h₂
  rw [add_mul]
  exact h₂.trans (Nat.add_le_add_left (by rw [mul_comm n]; exact Nat.mul_le_mul_left _ h₁) _)

end PermAllN.Wave93
