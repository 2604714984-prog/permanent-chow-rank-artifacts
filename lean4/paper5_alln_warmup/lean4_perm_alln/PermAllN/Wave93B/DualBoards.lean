module
public import PermAllN.Wave93B.Residual

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

variable {K I : Type*} [Field K] {L : I → Parent K n} {j t : ℕ}

def opp (B : Box n) : Box n := (B.1ᶜ,B.2ᶜ)
theorem opp_inv (B : Box n) : opp (opp B) = B := by simp [opp]
theorem opp_inj : Function.Injective (opp (n := n)) := Function.LeftInverse.injective opp_inv

def retained (L : I → Parent K n) (P : Finset I) (j : ℕ) :=
  (levels n j ×ˢ levels n j) \ (cornersB (chartSpace L P j (n-j))).image opp

theorem retained_sizes (P : Finset I) (u) (hu : u ∈ retained L P j) :
    u.1.card=j ∧ u.2.card=j := by
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_sdiff.mp hu).1
  exact ⟨(mem_powersetCard.mp hx).2,(mem_powersetCard.mp hy).2⟩

variable [CharZero K]
theorem retained_closed (P : Finset I) (ht : t ≤ j) (hj : j ≤ n) :
    SubBoards (retained L P j) t ⊆ retained L P t := by
  intro B hb
  obtain ⟨hb,U,hu,h₁,h₂⟩ := mem_filter.mp hb
  refine mem_sdiff.mpr ⟨hb,?_⟩
  intro he
  obtain ⟨A,ha,rfl⟩ := mem_image.mp he
  apply (mem_sdiff.mp hu).2
  apply mem_image.mpr
  refine ⟨opp U,?_,opp_inv U⟩
  have e := descend (L := L) (P := P) (j := t) (Nat.sub_le_sub_left ht n)
  rw [show t+ (n-t-(n-j)) = j by omega] at e
  have hx := retained_sizes P _ hu
  exact e (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [opp,card_compl,hx]⟩,
      mem_powersetCard.mpr ⟨subset_univ _,by simp [opp,card_compl,hx]⟩⟩,
    A,ha,(compl_le_compl h₁).trans (by simp [opp]),(compl_le_compl h₂).trans (by simp [opp])⟩)

variable [Fintype I] {w : I → K}
abbrev kept (L : I → Parent K n) (P : Finset I) (j : ℕ) := a L P j - b L P j

theorem kept_sum (h : TrueTable w L) (P : Finset I) (j : ℕ) :
    kept L P j + residual L P j = n.choose j ^2 := by
  have := (prefix_equations h P j).2.1
  have := (prefix_order L P j).1
  unfold kept;omega

theorem retained_card (h : TrueTable w L) (P : Finset I) (hj : j ≤ n) :
    (retained L P j).card = kept L P j := by
  rw [retained,card_sdiff_of_subset,card_product,levels_card,card_image_of_injective _ opp_inj,
    cornersB_card,chart_dim h P (Nat.add_sub_of_le hj),← sq,← kept_sum h P j,Nat.add_sub_cancel]
  intro B hB
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hB
  have hx := board_sizes _ ha
  exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [opp,card_compl,hx,Nat.sub_sub_self hj]⟩,
    mem_powersetCard.mpr ⟨subset_univ _,by simp [opp,card_compl,hx,Nat.sub_sub_self hj]⟩⟩

theorem floor_kept (h : TrueTable w L) (P : Finset I) {p q x R s : ℕ}
    (hj : j ≤ n) (hr : R ≤ kept L P j)
    (ht : t ≤ j) (hp : 0 < p) (hq : p ≤ q) (hx : 0 < x)
    (he : Supports n j t p q x)
    (hb : s^q * (x^2)^p < (cascade n j t x ^ 2)^q * R^p) :
    s+1 ≤ kept L P t := by
  rw [← retained_card h P hj] at hr
  rw [← retained_card h P (ht.trans hj)]
  exact (board_cut ht hp hq hx he hb (retained_sizes P) hr).trans (card_le_card (retained_closed P ht hj))

omit [CharZero K] in
theorem linear_cap (L : I → Parent K n) (P : Finset I) : kept L P 1 ≤ P.card * n := by
  have h : a L P 1 ≤ finrank K (Ambient K P n 1) := Submodule.finrank_le _
  rw [ambient_dim,Fintype.card_coe,Nat.choose_one_right] at h
  exact (Nat.sub_le ..).trans h

end PermAllN.Wave93B

