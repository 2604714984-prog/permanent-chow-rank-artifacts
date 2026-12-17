module
public import PermAllN.Wave93B.Pure

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

variable {U : Submodule K (V K n)} {x : V K n}

theorem small_multiple (ht : t ∉ B) (hb : B.card=8)
    (hd : finrank K U < 6) (hp : Supported t B 2 x)
    (h : ∀ k ∈ B, k ≠ j → x ⋄ z K k ∈ U) : x=0 := by
  apply supported_zero ht hp
  intro l hl
  by_contra e
  let R := (B.erase j).erase l
  have hr : 6 ≤ R.card := by
    unfold R
    rw [card_erase_eq_ite,card_erase_eq_ite]
    split_ifs <;> omega
  have hm : R.card.choose 1 ≤ finrank K U := by
    apply multiple_rank (fun h => ht (mem_erase.mp (mem_erase.mp h).2).2) (by simp) e
    intro S hS
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    obtain ⟨k,rfl⟩ := card_eq_one.mp hc
    obtain ⟨_,hk⟩ := mem_erase.mp (hs (mem_singleton_self _))
    exact ⟨_,h k (mem_erase.mp hk).2 (mem_erase.mp hk).1,fun _ _ => rfl⟩
  rw [Nat.choose_one_right] at hm
  omega

theorem avoid_coord (ht : t ∉ B) (hb : B.card=8)
    (hd : finrank K U < 6) (hj : j ∈ B)
    (h : ∀ k ∈ B, ∃ y : V K n, x ⋄ z K k - y ⋄ z K j ∈ U)
    (l : Fin n) (_hl : l ∈ B) (hne : l ≠ j) : x {t,l} = 0 := by
  by_contra e
  let R := (B.erase j).erase l
  have hr : 6 ≤ R.card := by
    unfold R
    rw [card_erase_eq_ite,card_erase_eq_ite]
    split_ifs <;> omega
  have hm : R.card.choose 1 ≤ finrank K U := by
    apply multiple_rank (fun h => ht (mem_erase.mp (mem_erase.mp h).2).2) (by simp) e
    intro S hS
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    obtain ⟨k,rfl⟩ := card_eq_one.mp hc
    obtain ⟨_,hk⟩ := mem_erase.mp (hs (mem_singleton_self _))
    obtain ⟨y,hy⟩ := h k (mem_erase.mp hk).2
    refine ⟨_,hy,?_⟩
    intro T hT
    have hjt : j ∉ T := fun e => by
      have := (mem_powersetCard.mp hT).1 e
      simp at this
    have hj' : j ≠ t := fun e => ht (e ▸ hj)
    rw [Pi.sub_apply,sqMul_comm y,sqMul_unit_apply,ite_eq_right (by simp [hjt,hj',hne.symm]),sub_zero]
  rw [Nat.choose_one_right] at hm
  omega

theorem no_square_error (ht : t ∉ B) (hb : B.card=8)
    (hd : finrank K U < 6)
    {D : Fin n → Fin n → V K n}
    (hp : ∀ i j, Supported t B 2 (D i j))
    (hs : ∀ i j, D i j = D j i)
    (hc : ∀ i j k, k ∈ B → D i k = 0 → D i j ⋄ z K k ∈ U)
    (hv : ∀ i j k, j ∈ B → k ∈ B → D i j ⋄ z K k - D i k ⋄ z K j ∈ U) :
    ∀ i j, D i j=0 := by
  have aux (i j) (hj : j ∈ B) (l) (hl : l ∈ B) (hne : l ≠ j) :=
    avoid_coord ht hb hd hj (x := D i j) (fun k hk => ⟨_,hv i j k hj hk⟩) l hl hne
  have a (i j) (hi : i ∈ B) (hj : j ∈ B) (hne : i ≠ j) : D i j = 0 := by
    apply supported_zero ht (hp i j)
    intro l hl
    by_cases e : l=j
    · rw [hs i j]
      exact aux _ _ hi l hl (by grind)
    exact aux _ _ hj l hl e
  have f := hc
  have b (i j) (hi : i ∈ B) : D i j = 0 := by
    exact small_multiple (j:=i) ht hb hd (hp i j) fun k hk he => f _ _ _ hk (a i k hi hk he.symm)
  intro i j
  apply small_multiple (j:=i) ht hb hd (hp i j)
  intro k hk _
  apply f _ _ _ hk
  rw [hs i k]
  exact b _ _ hk

end Star

end PermAllN.Wave93B

