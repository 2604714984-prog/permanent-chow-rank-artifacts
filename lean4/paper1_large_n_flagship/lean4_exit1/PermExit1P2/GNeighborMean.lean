module

public import PermExit1P2.ChartProduct

@[expose] public section
noncomputable section
namespace Perm86.P2.Ground
open Finset Module Submodule Starting
open _root_.Perm86.P2.Lex

universe u
variable {K : Type u} [Field K] {n m s q : ℕ} {R P : Flags n}

theorem freeDefect (X : Space K n 1) (e : Labels R m) (hq : q ≤ m) :
    avgDefect (e.linear X) q ≤ siteDefect X R q := by
  have hc : Rᶜ.card = m := by rw [← e.onto,card_map,card_univ,Fintype.card_fin]
  have hp : 0 < (m.choose q:ℝ) := by exact_mod_cast Nat.choose_pos hq
  let F := fun S : Flags n => ((R ∪ S).card:ℝ)-dim (cols X (R ∪ S))
  let z := (R.card:ℝ)-dim (cols X R)
  have r : ∑ T ∈ (univ : Flags m).powersetCard q, F (T.map e.f) =
      ∑ S ∈ Rᶜ.powersetCard q, F S := by
    apply sum_bij (fun T _ => T.map e.f)
    · intro T ht
      exact mem_powersetCard.mpr ⟨e.subset T,by rw [card_map];exact (mem_powersetCard.mp ht).2⟩
    · exact fun _ _ _ _ he => Finset.map_injective _ he
    · intro S hs
      obtain ⟨T,rfl⟩ := e.fromFree S (mem_powersetCard.mp hs).1
      exact ⟨T,mem_powersetCard.mpr ⟨subset_univ _,
        by rw [← card_map (f:=e.f)];exact (mem_powersetCard.mp hs).2⟩,rfl⟩
    exact fun _ _ => rfl
  have h : ∑ T ∈ (univ : Flags m).powersetCard q, ((T.card:ℝ)-dim (cols (e.linear X) T)+z) ≤
      ∑ T ∈ (univ : Flags m).powersetCard q, F (T.map e.f) := by
    apply sum_le_sum
    intro T _
    unfold F z
    rw [card_union_of_disjoint (e.disj (Subset.refl R) T),card_map,Nat.cast_add]
    linarith only [Tall.cutCols X R (T.map e.f),e.ranks X T]
  rw [sum_add_distrib,sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul,r] at h
  change fixedMean _ _ q ≤ fixedMean Rᶜ F q-z
  rw [fixedMean,fixedMean,hc,card_univ,Fintype.card_fin,le_sub_iff_add_le,div_add' _ _ _ hp.ne',
    div_le_div_iff_of_pos_right hp]
  simpa only [mul_comm z] using h

end Perm86.P2.Ground
