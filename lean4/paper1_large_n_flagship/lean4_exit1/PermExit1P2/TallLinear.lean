module

public import PermExit1P2.TallTrim
public import PermExit1P2.LexColumns

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex

theorem pinsCard {S : Flags n} (hs : S ⊆ U) (k : ℕ) :
    (U.card:ℝ) * ∑ T ∈ U.powersetCard k, ((T ∩ S).card:ℝ) =
      (S.card:ℝ) * (U.card.choose k:ℝ) * k := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases hu : U.card = 0
    · have := card_le_card hs
      simp [hu,show S.card = 0 by omega]
    have p (i) (hi : i ∈ S) :
        ∑ T ∈ U.powersetCard (k+1), (if i ∈ T then (1:ℝ) else 0) =
        (↑((U.card-1).choose k):ℝ) := by
      rw [← sum_filter,← pinSum U (fun _ => (1:ℝ)) i (hs hi)]
      simp [card_erase_of_mem (hs hi)]
    have a (T : Flags n) :
        ((T ∩ S).card:ℝ) = ∑ i ∈ S, if i ∈ T then (1:ℝ) else 0 := by
      rw [sum_boole,inter_comm,filter_mem_eq_inter]
    simp_rw [a]
    rw [sum_comm,sum_congr rfl p,sum_const,nsmul_eq_mul,mul_left_comm,pinDen _ _ (by omega)]
    push_cast
    ring

theorem lowerLinear (L : Parent K n) (R : Flags n) {M : ℕ} (hm : 0 < M) (h : M ≤ Rᶜ.card)
    (u : c*Rᶜ.card ≤ M) {S : Flags n} (hs : S ⊆ Rᶜ) :
    c*S.card-totalMean L R M ≤ dim (slotSpan L (R ∪ S))-dim (slotSpan L R) := by
  let a := dim (slotSpan L (R ∪ S))-dim (slotSpan L R)
  have p : (0:ℝ) < Rᶜ.card := by exact_mod_cast (show 0 < Rᶜ.card by omega)
  have q : (0:ℝ) < Rᶜ.card.choose M := by exact_mod_cast Nat.choose_pos h
  have g : ∑ T ∈ Rᶜ.powersetCard M, ((T ∩ S).card:ℝ) ≤
      ∑ T ∈ Rᶜ.powersetCard M, (a+nullity L (R ∪ T)) := by
    apply sum_le_sum
    intro T _
    have b := nullityMono L (show R ∪ (T ∩ S) ⊆ R ∪ T from union_subset_union (Subset.refl _) inter_subset_left)
    have d : Disjoint R (T ∩ S) := disjoint_left.mpr fun i hi hi' =>
      mem_compl.mp (hs (mem_inter.mp hi').2) hi
    have e : dim (slotSpan L (R ∪ (T ∩ S))) ≤ dim (slotSpan L (R ∪ S)) := by
      apply dim_mono
      apply span_mono
      exact Set.image_mono (show (↑(R ∪ (T ∩ S)) : Set (Fin n)) ⊆ ↑(R ∪ S) from
        union_subset_union (Subset.refl _) inter_subset_right)
    change _ ≤ a + _
    unfold a
    have z := nullityNonneg L R
    unfold nullity at b z ⊢
    rw [card_union_of_disjoint d,Nat.cast_add] at b
    linarith
  rw [sum_add_distrib,sum_const,card_powersetCard,nsmul_eq_mul] at g
  have v := mul_le_mul_of_nonneg_left g p.le
  rw [pinsCard hs] at v
  change c*S.card-_ ≤ a
  rw [sub_le_comm,totalMean,fixedMean,le_div_iff₀ q]
  apply le_of_mul_le_mul_left _ p
  linarith only [v,mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (S.card:ℝ)*Rᶜ.card.choose M)]

theorem cutCols (X : Space K n 1) (R S : Flags n) :
    dim (cols X (R ∪ S))-dim (cols X R) ≤ dim (cols (clean X R) S) := by
  let f := (inclusion (show clean X R ≤ X from inf_le_left)).dualMap
  have k : LinearMap.ker f ≤ cols X R := by
    intro y hy
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=cols X R),mem_dualAnnihilator]
    intro x hx
    have h : x.val ∈ clean X R := by
      refine ⟨x.property,LinearMap.mem_ker.mpr ?_⟩
      funext A
      obtain ⟨i,hi,hr⟩ := (mem_filter.mp A.property).2
      have a : A.val = (⟨{i},by simp⟩ : Word n 1) := by
        apply Subtype.ext
        exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simp [A.val.property]) |>.symm
      change x.val A.val = 0
      rw [a]
      exact (mem_dualCoannihilator x).mp hx (column X i) (subset_span ⟨i,hr,rfl⟩)
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hy) (⟨x.val,h⟩ : clean X R)
  have l : cols X R ≤ LinearMap.ker f := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact LinearMap.ext fun x => cleanZero x.property _ hi (mem_singleton_self i)
  have eq : (cols X (R ∪ S)).map f = cols (clean X R) S := by
    have a : (cols X R).map f = ⊥ := eq_bot_iff.mpr (by
      rintro _ ⟨y,hy,rfl⟩;exact LinearMap.mem_ker.mp (l hy))
    rw [show cols X (R ∪ S) = cols X R ⊔ cols X S by
      rw [cols,coe_union,Set.image_union,span_union];rfl,Submodule.map_sup,a,bot_sup_eq,cols,map_span,Set.image_image]
    rfl
  have h := rankOfMap f (cols X (R ∪ S))
  rw [eq] at h
  linarith only [h,dim_mono (inf_le_right.trans k : cols X (R ∪ S) ⊓ LinearMap.ker f ≤ cols X R)]

theorem selectLinear (L : Parent K n) (R : Flags n) {M : ℕ} (hm : 0 < M) (h : M ≤ Rᶜ.card)
    (u : c*Rᶜ.card ≤ M) {X : Space K n 1} (x : matchesRank L X) :
    ∃ H ⊆ Rᶜ, c*H.card ≤ 2*totalMean L R M ∧
    ∀ S ⊆ Rᶜ \ H, c*S.card/2 ≤ dim (cols (clean X R) S) := by
  let f := fun S => dim (cols (clean X R) S)
  have z : f ∅ = 0 := by rw [show f ∅ = dim (cols (clean X R) ∅) by rfl,cols,coe_empty,Set.image_empty,span_empty];simp [dim]
  have l (S) (hs : S ⊆ Rᶜ) : c*S.card-totalMean L R M ≤ f S := by
    have g := lowerLinear L R hm h u hs
    rw [x _,x _] at g
    exact g.trans (cutCols _ _ _)
  have m (H S) : f (H ∪ S) ≤ f H + f S := by
    unfold f cols dim
    rw [coe_union,Set.image_union,span_union]
    exact_mod_cast Nat.le.intro (finrank_sup_add_finrank_inf_eq _ _)
  obtain ⟨H,hs,g,t⟩ := exceptionChoice Rᶜ f (fun _ => f) z l (fun H _ S _ _ => m H S)
  exact ⟨H,hs,g,fun S hS => t S (hS.trans sdiff_subset)
    (disjoint_left.mpr fun _ a b => (mem_sdiff.mp (hS b)).2 a)⟩
