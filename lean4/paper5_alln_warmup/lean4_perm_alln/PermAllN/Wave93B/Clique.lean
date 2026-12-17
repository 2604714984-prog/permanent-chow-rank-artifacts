module
public import PermAllN.Wave93B.Wall

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

variable {U : Submodule K (V K n)} {D : Fin n → Fin n → V K n} {r l : Fin n}

theorem unit_piv {S : Face n} (h : unit K S ∈ U) : S ∈ piv U := by
  refine (mem_piv _ _).mpr ⟨_,h,by simp [unit],?_⟩
  intro T ht
  by_cases e : T=S
  · rw [e]
  simp [unit,e] at ht

theorem edge_count {R : Face n} (ht : t ∉ R) (hi : i ∉ R)
    (h : ∀ j ∈ R, ∀ k ∈ R, j ≠ k → unit K {t,i,j,k} ∈ U) :
    R.card.choose 2 ≤ finrank K U := by
  rw [← card_powersetCard,← piv_card]
  apply card_le_card_of_injOn fun S => ({t,i} : Face n) ∪ S
  · intro S hs
    obtain ⟨hS,hc⟩ := mem_powersetCard.mp hs
    obtain ⟨j,k,hjk,rfl⟩ := card_eq_two.mp hc
    change ({t,i} : Face n) ∪ {j,k} ∈ piv U
    rw [show ({t,i} : Face n) ∪ {j,k} = {t,i,j,k} by ext;simp;tauto]
    exact unit_piv (h j (hS (by simp)) k (hS (by simp)) hjk)
  intro S hs T hT e
  have aux (X) (h : X ∈ R.powersetCard 2) : Disjoint ({t,i} : Face n) X := by
    obtain ⟨hx,_⟩ := mem_powersetCard.mp h
    exact disjoint_left.mpr (by intro x h h'; have := hx h';simp at h;grind)
  simpa only [union_sdiff_cancel_left (aux _ hs),union_sdiff_cancel_left (aux _ hT)]
    using congrArg (fun X => X \ ({t,i} : Face n)) e

theorem fan_count {R : Face n} (ht : t ∉ R) (hi : i ∉ R) (hj : j ∉ R)
    (h : ∀ k ∈ R, unit K {t,i,j,k} ∈ U) : R.card ≤ finrank K U := by
  rw [← piv_card]
  apply card_le_card_of_injOn (fun k => ({t,i,j,k} : Face n))
  · exact fun k hk => unit_piv (h k hk)
  intro k hk l _ e
  dsimp only at e
  have he : k ∈ ({t,i,j,l} : Face n) := by rw [← e];simp
  simp at he;grind

set_option maxHeartbeats 900000 in
theorem alpha_zeros [CharZero K] (ht : t ∉ B) (hi : i ∈ B)
    (hf : Flat B U) (hc : linked B i D U)
    (h : ∀ j ∈ B.erase i, ∀ k ∈ B.erase i, j ≠ k →
      alpha D t i j + alpha D t i k ≠ 0 → unit K {t,i,j,k} ∈ wall U i) :
    ∀ j ∈ B.erase i, alpha D t i j = 0 := by
  classical
  let b := alpha D t i
  let R := B.erase i
  have ti : i ≠ t := by grind
  have tr : t ∉ R := by simp [R,ht]
  have ir : i ∉ R := by simp [R]
  have hR : 6 ≤ R.card := by
    have := hf.sizes
    unfold R
    rw [card_erase_of_mem hi];omega
  intro j hj
  by_contra he
  have hj' : j ∈ R := hj
  have ne (x : K) (hx : x ≠ 0) : x+x ≠ 0 := by rw [← two_mul];exact mul_ne_zero two_ne_zero hx
  have hsmall : finrank K (wall U i) ≤ 2 := by
    by_cases hz : ∀ k ∈ R, b k = b j
    · have e := edge_count (U:=wall U i) tr ir (fun a ha k hk hne => h a ha k hk hne
        (by change b a + b k ≠ 0;rw [hz a ha,hz k hk];exact ne _ he))
      have hle : wall U i ≤ U := fun _ h => h.1
      have hd : 15 ≤ R.card.choose 2 := Nat.choose_le_choose 2 hR
      have := Submodule.finrank_mono hle
      have := hf.large
      omega
    push Not at hz
    obtain ⟨k,hk,hb⟩ := hz
    obtain ⟨ki,hk'⟩ := mem_erase.mp hk
    obtain ⟨ji,hj''⟩ := mem_erase.mp hj'
    have := alpha_wall ht ti ti (.inl rfl) hk' hj'' ki.symm ji.symm ki.symm ji.symm hc hb
    have := hf.large
    rcases hf.sizes with h'|h'
    · have hle : wall U i ≤ U := fun _ h => h.1
      exact (Submodule.finrank_mono hle).trans (hf.small h')
    omega
  let T := R.erase j
  let A := T.filter fun k => b j + b k ≠ 0
  have hA : A.card ≤ 2 := by
    apply le_trans _ hsmall
    apply fan_count (t:=t) (i:=i) (j:=j)
    · exact fun e => tr (mem_erase.mp (mem_filter.mp e).1).2
    · exact fun e => ir (mem_erase.mp (mem_filter.mp e).1).2
    · exact fun e => (mem_erase.mp (mem_filter.mp e).1).1 rfl
    intro k hk
    obtain ⟨ha,he⟩ := mem_filter.mp hk
    exact h j hj k (mem_erase.mp ha).2 (mem_erase.mp ha).1.symm he
  have hl : 3 ≤ (T \ A).card := by
    rw [card_sdiff_of_subset (show A ⊆ T from filter_subset _ _),show T.card=R.card-1 from card_erase_of_mem hj']
    omega
  have eh (k) (hk : k ∈ T \ A) : b k = - b j := by
    obtain ⟨hT,hk⟩ := mem_sdiff.mp hk
    have hx : b j + b k=0 := Classical.byContradiction fun e => hk (mem_filter.mpr ⟨hT,e⟩)
    exact eq_neg_of_add_eq_zero_right hx
  have hsub : T \ A ⊆ R := sdiff_subset.trans (erase_subset ..)
  have hl' : 3 ≤ (T \ A).card.choose 2 := Nat.choose_le_choose 2 hl
  apply (show ¬3 ≤ 2 by decide)
  apply hl'.trans
  apply le_trans _ hsmall
  apply edge_count (t:=t) (i:=i) (fun h => tr (hsub h)) (fun h => ir (hsub h))
  intro a ha k hk hne
  apply h _ (hsub ha) _ (hsub hk) hne
  change b a + b k ≠ 0
  rw [eh _ ha,eh _ hk]
  exact ne _ (neg_ne_zero.mpr he)

end Star

end PermAllN.Wave93B

