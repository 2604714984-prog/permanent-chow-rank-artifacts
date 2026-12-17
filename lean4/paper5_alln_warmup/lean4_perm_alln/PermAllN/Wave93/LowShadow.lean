module
public import PermAllN.Wave93.Switch
public import PermAllN.Wave93.MatchShadow

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable {F H O : Finset (Face n)} {j : ℕ}

theorem mixed_incidence (hf : ∀ S ∈ F, S.card = j) (ho : ∀ Z ∈ O, Z.card = j+2)
    (he : (missed F O j).card * (j+2).choose j ≤ (mixedSet F O j).card) :
    F.card * n.choose (j+2) ≤ O.card * n.choose j := by
  classical
  let U := missed F O j
  let D := O ∪ U
  let f := fun V => (inside F V).card
  let g := fun V => if Mixed F j V then 1 else 0
  let b := (j+2).choose j
  have hi : D ⊆ levels n (j+2) := by
    intro Z hz
    rcases mem_union.mp hz with hz|hz
    · exact mem_powersetCard.mpr ⟨subset_univ _,ho _ hz⟩
    exact (mem_sdiff.mp (mem_filter.mp hz).1).1
  have ha : ∑ V ∈ D, f V = F.card * (n-j).choose 2 := by
    have a := inside_sum F hf (j+2) (by omega)
    rw [show j+2-j = 2 by omega] at a
    apply Eq.trans _ a
    apply sum_subset hi
    intro Z hz hn
    exact Nat.eq_zero_of_not_pos (fun h => hn (mem_union_right _ (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hz,fun he => hn (mem_union_left _ he)⟩,h⟩)))
  have hg : ∑ V ∈ D, g V = (mixedSet F O j).card + (mixedSet F U j).card := by
    have hd : Disjoint O U := disjoint_left.mpr fun _ h hu => (missed_facts hu).2.1 h
    unfold D g
    rw [sum_union hd,← sum_filter,← sum_filter]
    simp [mixedSet]
  have hd : ∑ V ∈ D, (f V + g V) ≤ ∑ _ ∈ D, b := by
    refine sum_le_sum fun V hv => ?_
    have hc := (mem_powersetCard.mp (hi hv)).2
    have sub : inside F V ⊆ V.powersetCard j := fun S hs =>
      mem_powersetCard.mpr ⟨(mem_filter.mp hs).2,hf S (mem_filter.mp hs).1⟩
    have hb : b = (V.powersetCard j).card := by rw [card_powersetCard,hc]
    rw [hb]
    unfold f g
    split
    next hm =>
      obtain ⟨_,_,_,R,hr,hrc,hrf⟩ := hm
      exact card_lt_card ⟨sub,fun h => hrf
        (mem_filter.mp (h (mem_powersetCard.mpr ⟨hr,hrc⟩))).1⟩
    next => simpa using card_le_card sub
  rw [sum_add_distrib,ha,hg,sum_const,smul_eq_mul] at hd
  have hcard := Nat.mul_le_mul_right b (card_union_le O U)
  rw [add_mul] at hcard
  have ht : F.card * (n-j).choose 2 ≤ O.card * b := by
    change U.card * b ≤ _ at he
    change D.card * b ≤ O.card * b + U.card * b at hcard
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show j ≤ j+2 by omega))
  rw [mul_assoc,Nat.choose_mul (by omega : j ≤ j+2),show j+2-j=2 by omega,
    ← mul_assoc,mul_right_comm F.card,mul_right_comm O.card]
  exact Nat.mul_le_mul_right _ ht

theorem clique (hf : ∀ S ∈ F, S.card = j) (hc : Covers F H O)
    {V} (hv : V ∈ missed F O j) (hm : ¬ Mixed F j V) :
    V.powersetCard 2 ⊆ levels n 2 \ H := by
  obtain ⟨he,_,S,hs,hsv⟩ := missed_facts hv
  intro e hh
  obtain ⟨ha,hb⟩ := mem_powersetCard.mp hh
  have ht : V \ e ∈ F := by
    by_contra hn
    exact hm ⟨S,hs,hsv,_,sdiff_subset,by rw [card_sdiff_of_subset ha,he,hb]; omega,hn⟩
  simpa only [Finset.sdiff_sdiff_eq_self ha] using gap_pair hf hc hv ht sdiff_subset

theorem three_shadow (hn : 1024 ≤ n) (hh : (levels n 2 \ H).card ≤ 8)
    (hf : ∀ S ∈ F, S.card = 3) (ho : ∀ Z ∈ O, Z.card = 5) (hc : Covers F H O) :
    F.card * n.choose 5 ≤ O.card * n.choose 3 := by
  have h₁ : (holes H).card ≤ 16 := by have := holes_bound H; omega
  have a : (missed F O 3).card ≤ (mixedSet F (missed F O 3) 3).card := by
    apply card_le_card
    intro V hv
    apply mixed_iff.mpr
    refine ⟨hv,?_⟩
    by_contra hm
    have ht := (card_le_card (clique hf hc hv hm)).trans hh
    rw [card_powersetCard,(missed_facts hv).1] at ht
    exact (by decide : ¬ Nat.choose (3+2) 2 ≤ 8) ht
  have e : (mixedSet F (missed F O 3) 3).card * 1000 ≤ (mixedSet F O 3).card * 80 :=
    mixed_bound hn (by decide : 3 ≤ 3) h₁ hf ho hc
  apply mixed_incidence hf ho
  change (missed F O 3).card * 10 ≤ _
  omega

theorem four_cliques (hh : (levels n 2 \ H).card ≤ 8) (hf : ∀ S ∈ F, S.card = 2)
    (hc : Covers F H O) :
    (missed F O 2).card ≤ (mixedSet F (missed F O 2) 2).card + 64 := by
  let B := levels n 2 \ H
  let C := (B ×ˢ B).image (fun p => p.1 ∪ p.2)
  have h : missed F O 2 ⊆ mixedSet F (missed F O 2) 2 ∪ C := by
    intro V hv
    by_cases hm : Mixed F 2 V
    · exact mem_union_left _ (mixed_iff.mpr ⟨hv,hm⟩)
    have hu := clique hf hc hv hm
    obtain ⟨_,_,S,hs,hsv⟩ := missed_facts hv
    exact mem_union_right _ (mem_image.mpr ⟨(S,V \ S),mem_product.mpr
      ⟨hu (mem_powersetCard.mpr ⟨hsv,hf S hs⟩),gap_pair hf hc hv hs hsv⟩,
      union_sdiff_of_subset hsv⟩)
  apply (card_le_card h).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add_left (card_image_le.trans (by
    rw [card_product]; exact Nat.mul_le_mul hh hh)) _

theorem two_shadow (hn : 1024 ≤ n) (hh : (levels n 2 \ H).card ≤ 8)
    (hf : ∀ S ∈ F, S.card = 2) (ho : ∀ Z ∈ O, Z.card = 4) (hc : Covers F H O) :
    F.card * (n.choose 4 - 64) ≤ O.card * n.choose 2 := by
  have hb : (holes H).card ≤ 16 := by have := holes_bound H; omega
  have a := four_cliques hh hf hc
  have e : (mixedSet F (missed F O 2) 2).card * 1000 ≤ (mixedSet F O 2).card * 64 :=
    mixed_bound hn (by decide : 2 ≤ 3) hb hf ho hc
  by_cases ht : levels n 2 ⊆ F
  · have h₁ : (mixedSet F O 2).card = 0 := by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro Z hz
      obtain ⟨_,_,_,R,_,hr,hrf⟩ := (mixed_iff.mp hz).2
      exact hrf (ht (mem_powersetCard.mpr ⟨subset_univ _,hr⟩))
    have h₂ : levels n 4 ⊆ O ∪ missed F O 2 := by
      intro V hv
      by_cases he : V ∈ O
      · exact mem_union_left _ he
      have he' := (mem_powersetCard.mp hv).2
      obtain ⟨S,hs,he''⟩ := exists_subset_card_eq (by omega : 2 ≤ V.card)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,he⟩,card_pos.mpr
        ⟨S,mem_filter.mpr ⟨ht (mem_powersetCard.mpr ⟨subset_univ _,he''⟩),hs⟩⟩⟩)
    have := (card_le_card h₂).trans (card_union_le _ _)
    rw [levels_card] at this
    have h₃ : F ⊆ levels n 2 := fun S hs => mem_powersetCard.mpr ⟨subset_univ _,hf S hs⟩
    rw [le_antisymm h₃ ht,levels_card,mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases hne : F.Nonempty
  · obtain ⟨S,hS⟩ := hne
    obtain ⟨R,hr,hnr⟩ := not_subset.mp ht
    have hm : Mixed F 2 univ :=
      ⟨S,hS,subset_univ _,R,subset_univ _,(mem_powersetCard.mp hr).2,hnr⟩
    obtain ⟨A,ha,z,_,hz,_,h⟩ := seam hf hm
    have hm' := many_switches hn (by decide : 2 ≤ 3) hb hf hc
      (by rw [card_insert_of_notMem hz,hf A ha]; decide : (insert z A).card ≤ 2+2) h
      (mixedSet F O 2) (fun _ a _ _ => a) (.inr le_rfl)
    apply (Nat.mul_le_mul_left F.card (Nat.sub_le _ _)).trans
    apply mixed_incidence hf ho
    change (missed F O 2).card * 6 ≤ _
    omega
  simp [not_nonempty_iff_eq_empty.mp hne]

end PermAllN.Wave93
