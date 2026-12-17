module
public import PermAllN.Wave93B.Delta

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

variable {Y O : Submodule K (V K n)} {l : Fin n} {x y : V K n}

structure Flat (B : Face n) (O : Submodule K (V K n)) : Prop where
  sizes : B.card=7 ∨ B.card=8
  small : B.card=7 → finrank K O ≤ 2
  large : finrank K O ≤ 7

theorem add_pure {a : ℕ} (h : Supported t B a x) (g : Supported t B a y) : Supported t B a (x+y) := by
  intro S he
  by_contra e
  have hx : x S = 0 := Classical.byContradiction fun a => e (h _ a)
  have hy : y S = 0 := Classical.byContradiction fun a => e (g _ a)
  simp [hx,hy] at he

variable {D : Fin n → Fin n → V K n}
def swapD (D : Fin n → Fin n → V K n) (i j k l : Fin n) :=
  D i j ⋄ E K k l + D k l ⋄ E K i j - (D i k ⋄ E K j l + D j l ⋄ E K i k)

def linked (B : Face n) (i : Fin n) (D : Fin n → Fin n → V K n) (U : Submodule K (V K n)) :=
  ∀ j ∈ B, ∀ k ∈ B, ∀ l ∈ B, swapD D i j k l ∈ U

theorem link_remainder (ht : t ∉ B) (hp : ∀ i j, Supported t B 2 (D i j))
    (hc : linked B i D O) (hz : i ∈ B ∨ ∀ j ∈ B, ∀ k ∈ B, D j k=0) :
    linked B i D (remainder O t B 4) := by
  intro j hj k hk l hl
  apply remainder_mem (hc j hj k hk l hl)
  unfold swapD
  rcases hz with hi|hz
  · exact pure_sub (add_pure (pure_step ht (hp i j) hk hl) (pure_step ht (hp k l) hi hj))
      (add_pure (pure_step ht (hp i k) hj hl) (pure_step ht (hp j l) hi hk))
  simp only [hz k hk l hl,hz j hj l hl,map_zero,LinearMap.zero_apply,add_zero]
  exact pure_sub (pure_step ht (hp i j) hk hl) (pure_step ht (hp i k) hj hl)

theorem off_error (ht : t ∉ B) (hi : i ≠ t) (hj : j ∈ B)
    (hd : Flat B O) (hc : linked B i D O) (a : Fin n) (_ha : a ∈ B) (ai : a ≠ i) (aj : a ≠ j) :
    D i j {t,a}=0 := by
  by_contra he
  let R := ((B.erase i).erase j).erase a
  have hr : B.card ≤ R.card+3 := by
    unfold R
    rw [card_erase_eq_ite,card_erase_eq_ite,card_erase_eq_ite]
    split_ifs <;> omega
  have hm : R.card.choose 2 ≤ finrank K O := by
    apply multiple_rank (show t ∉ R by simp [R,ht]) (show a ∉ R by simp [R]) he
    intro S hS
    obtain ⟨hs,h2⟩ := mem_powersetCard.mp hS
    obtain ⟨k,l,hkl,rfl⟩ := card_eq_two.mp h2
    have hk := hs (mem_insert_self ..)
    have hl := hs (mem_insert_of_mem (mem_singleton_self _))
    simp only [R,mem_erase] at hk hl
    refine ⟨_,hc _ hj k hk.2.2.2 l hl.2.2.2,?_⟩
    intro T hT
    have hx : i ∉ T := fun h => (mem_erase.mp (mem_erase.mp (mem_erase.mp
      ((mem_powersetCard.mp hT).1 h)).2).2).1 rfl
    have hy : j ∉ T := fun h => (mem_erase.mp (mem_erase.mp ((mem_powersetCard.mp hT).1 h)).2).1 rfl
    have hj' : j ≠ t := fun e => ht (e ▸ hj)
    have h₁ : i ∉ T ∪ {t,a} := by simp [hx,hi,ai.symm]
    have h₂ : j ∉ T ∪ {t,a} := by simp [hy,hj',aj.symm]
    unfold swapD
    rw [Pi.sub_apply,Pi.add_apply,Pi.add_apply,no_hit _ (.inl h₁),no_hit _ (.inl h₂),
      no_hit _ (.inl h₁),E_dist hkl,add_zero,add_zero,sub_zero]
  rcases hd.sizes with h|h
  · have he' : 6 ≤ R.card.choose 2 := Nat.choose_le_choose 2 (by omega : 4 ≤ R.card)
    have := hd.small h;omega
  have he' : 10 ≤ R.card.choose 2 := Nat.choose_le_choose 2 (by omega : 5 ≤ R.card)
  have := hd.large;omega

end Star

end PermAllN.Wave93B

