module
public import PermExit4.Division

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {J K : Type*} [Field K] [Fintype J] [DecidableEq J]
  {B C S : Finset J} {d k : ℕ}
variable {A : Type*} {s : Finset A} {b : A → Finset J} {c : A → K}
  {x : Words J K}

theorem pure_disjoint (hd : Disjoint B C) (hx : x ∈ low J K (k+1)) :
    level C 0 (level B k x) = level B k x := by
  funext S
  rw [level_apply, level_apply]
  by_cases h : (B ∩ S).card = k
  · by_cases hs : k+1 ≤ S.card
    · simp [hx S hs]
    have he : B ∩ S = S := Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
    have h' : Disjoint S C := hd.mono_left (show S ⊆ B by
      exact he ▸ (show B ∩ S ⊆ B from inter_subset_left))
    simp [Finset.disjoint_iff_inter_eq_empty.mp h'.symm]
  · simp [h]

theorem pure_down (hd : Disjoint B C) (hx : x ∈ low J K (k+1)) :
    down C (level B k x) = 0 := by
  simpa only [pure_disjoint hd hx] using down_zero C (level B k x)

theorem pure_other [CharZero K] (hd : ∀ i ∈ s, Disjoint B (b i))
    (hp : ∀ i ∈ s, 0 < (b i).card)
    (hb : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hx : x ∈ low J K (k+1)) (he : level B k x ∈ other b c s (k+1)) :
    level B k x = 0 := by
  obtain ⟨g,hg,h⟩ := he
  have h1 := congrArg (level B k) h
  rw [map_sum, level_idem] at h1
  rw [← h1]
  refine sum_eq_zero fun i hi => ?_
  rw [level_comm (hd i hi)]
  have hi' := congrArg (down (b i)) h1
  rw [map_sum, pure_down (hd i hi) hx, sum_eq_single_of_mem i hi] at hi'
  · rw [level_comm (hd i hi)] at hi'
    have h0 := pure_disjoint (hd i hi) (hg i hi)
    have hd0 := pure_down (hd i hi) (hg i hi) (k := k)
    have hl := ladder (b i) 0 (level B k (g i))
    have h2 := block_level (b i) (c i) 0 (level B k (g i))
    rw [h0] at hl h2
    rw [h2, map_add, map_smul, hd0, smul_zero, add_zero] at hi'
    have hz := raise_injective (by simpa using hp i hi : 2*0 < (b i).card) h0 hi'
    rw [hz, map_zero]
  · intro j hj hn
    rw [level_comm (hd j hj), down_comm (hb i j hn.symm),
      pure_down (hd i hi) (hg j hj), map_zero]

/-- The exceptional summand in a short block is its pure middle raising kernel. -/
theorem divide_short [CharZero K] {a : K} {r : ℕ} (hp : 0 < r) (hr : 2*r = B.card)
    (hd : ∀ i ∈ s, Disjoint B (b i)) (hn : ∀ i ∈ s, 0 < (b i).card)
    (hb : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hx : x ∈ low J K (r+1))
    (he : ∀ k, level B (k+1) (block B a x) ∈ other b c s (r+1)) :
    up B (level B r x) = 0 ∧ ((r : K) - a) • level B r x = 0 ∧
    x - level B r x ∈ other b c s r := by
  have z1 := other_high hd (he r) le_rfl
  rw [level_idem, level_block, high_zero B hx le_rfl, smul_zero, add_zero] at z1
  have dz : down B (level B r x) = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have ht := down_level B k x
    have hl := ladder B (k+1) x
    rw [z1, map_zero, ← hr, Nat.cast_mul, Nat.cast_ofNat, sub_self, zero_smul, add_zero] at hl
    apply raise_injective (k := k) (B := B) (by omega)
    · rw [← ht, level_idem]
    · rw [← hl, map_zero]
  have h0 := he (r-1)
  rw [level_block, Nat.sub_add_cancel hp] at h0
  have h1 := other_down hd h0
  rw [map_add, map_smul, dz, smul_zero, add_zero, Nat.add_sub_cancel] at h1
  have hy := raise_cancel hd (by omega) (level_idem B (r-1) x) h1
  have h2 := (other b c s (r+1)).sub_mem h0 (other_up hd hy)
  rw [add_sub_cancel_left, ← map_smul] at h2
  have h3 := pure_other hd hn hb (Submodule.smul_mem _ _ hx) h2
  rw [map_smul] at h3
  refine ⟨z1,h3,?_⟩
  have hs := sum_level B hx
  rw [sum_range_succ] at hs
  rw [← eq_sub_iff_add_eq.mpr hs]
  refine Submodule.sum_mem _ fun k hk => ?_
  exact divide_below hd (by omega : 2*(r-1) ≤ B.card+1) hy he (by have := mem_range.mp hk; omega)

end PermExit4

