module

public import PermExit1P2.DOutPattern

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical

universe u
variable {K : Type u} [Field K] {n s : ℕ} {L : Parent K n} {src : P2NumericInterface}

open Quad

variable {m d h x : ℕ} {z : EndPlan src}

variable {S H F : Flags n}

theorem fiber (hH : H ⊆ S) (hF : F ⊆ H) (h : H.card ≤ d) :
    ((S.powersetCard d).filter (fun W => W ∩ H = F)).card =
      Nat.choose (S.card-H.card) (d-F.card) := by
  rw [← card_sdiff_of_subset hH,← card_powersetCard]
  refine card_bij' (fun W _ => W \ H) (fun T _ => T ∪ F) ?_ ?_ ?_ ?_
  · intro W hW
    obtain ⟨hW,a⟩ := mem_filter.mp hW
    obtain ⟨u,k⟩ := mem_powersetCard.mp hW
    have j := card_sdiff_add_card_inter W H
    rw [a,k] at j
    exact mem_powersetCard.mpr ⟨fun i hi => mem_sdiff.mpr
      ⟨u (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩,by omega⟩
  · intro T hT
    obtain ⟨a,k⟩ := mem_powersetCard.mp hT
    have v : Disjoint T H := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (a hi)).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (a.trans sdiff_subset)
      (hF.trans hH),?_⟩,?_⟩
    · rw [card_union_of_disjoint (v.mono_right hF),k,Nat.sub_add_cancel ((card_le_card hF).trans h)]
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp v,empty_union,
      inter_eq_left.mpr hF]
  · intro W hW
    rw [← (mem_filter.mp hW).2,sdiff_union_inter]
  intro T hT
  have a := (mem_powersetCard.mp hT).1
  ext i
  simp only [mem_sdiff,mem_union]
  exact ⟨fun q => q.1.resolve_right (fun g => q.2 (hF g)),
    fun q => ⟨.inl q,(mem_sdiff.mp (a q)).2⟩⟩

theorem averagePatterns (hH : H ⊆ S) (h : H.card ≤ d) (f : Flags n → ℝ) :
    (∑ F ∈ H.powerset, pWeight S.card d H.card F.card * f F) =
      fixedMean S (fun W => f (W ∩ H)) d := by
  have g (F : Flags n) (hF : F ∈ H.powerset) :
      pWeight S.card d H.card F.card * f F =
        (∑ W ∈ S.powersetCard d, if W ∩ H = F then f F else 0) / S.card.choose d := by
    rw [← sum_filter, sum_const,nsmul_eq_mul,fiber hH (mem_powerset.mp hF) h,pWeight,div_mul_eq_mul_div]
  rw [sum_congr rfl g]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_comm, fixedMean, div_eq_mul_inv]
  congr 1
  apply sum_congr rfl
  intro W _
  simp

theorem weightsOne (hH : H ⊆ S) (h : H.card ≤ d) (hu : d ≤ S.card) :
    ∑ F ∈ H.powerset, pWeight S.card d H.card F.card = 1 := by
  simpa using (averagePatterns hH h (fun _ => 1)).trans (fixedUnit S d hu 1)

theorem dPattern {V : Space K n s} (H : Flags n) (f : ℕ → ℝ) :
    ∑ k ∈ range (timeEnd n), dim (part H V k)*f k =
      ∑ F ∈ H.powerset, dim (part H V (number F))*f (number F) := by
  let D := H.powerset.image number
  have h : D ⊆ range (timeEnd n) := by
    intro k hk
    obtain ⟨F,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (below F)
  rw [← sum_subset h, sum_image (fun _ _ _ _ he => numberInj he)]
  intro k _ hk
  have p : part H V k = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    show x = 0
    funext A
    by_contra a
    exact hk (mem_image.mpr ⟨A.val ∩ H,mem_powerset.mpr inter_subset_right,support H V k x hx A a⟩)
  simp [p,dim]
