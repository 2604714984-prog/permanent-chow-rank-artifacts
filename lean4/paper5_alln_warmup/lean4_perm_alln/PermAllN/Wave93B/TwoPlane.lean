module
public import PermAllN.Wave93B.PivotPlane

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

variable {Y O : Submodule K (V K n)}

theorem finish_plane (ht : t ∉ B) (hf : Flat B (remainder O t B 4))
    (hy : piv Y = good t B 2) (hh : ∀ x ∈ Y, Homog 2 x) (ho : PairingIn Y Y O)
    (c : Fin n → K) (hc : ∀ i j, j ∈ B → (z K i + c i • z K t) ⋄ z K j ∈ Y)
    (hg : ∀ i ∈ B, ∀ j ∈ B, E K i j ∈ Y) (i j : Fin n) :
    (z K i + c i • z K t) ⋄ (z K j + c j • z K t) ∈ Y := by
  let w := fun i => z K i + c i • z K t
  have hw (i) : Homog 1 (w i) := hom1_of_offset (i:=i) (t:=t) (c:=c i) rfl
  obtain ⟨e,hp,he⟩ := split_off (le_of_eq hy.symm) hh ((hw i).prod (hw j))
  have em (k l) (hk : k ∈ B) (hl : l ∈ B) :
      e ⋄ E K k l ∈ remainder O t B 4 := by
    apply remainder_mem _ (pure_step ht hp hk hl)
    have a := ho _ (hc i k hk) _ (hc j l hl)
    change (w i ⋄ z K k) ⋄ (w j ⋄ z K l) ∈ O at a
    rw [← sqMul_assoc,sqMul_assoc (w i) (z K k),sqMul_comm (z K k) (w j),← sqMul_assoc,
      sqMul_assoc] at a
    have b := ho _ he _ (hg k hk l hl)
    rw [map_sub sqMul,LinearMap.sub_apply] at b
    exact (O.sub_mem_iff_right a).mp b
  have hz : e=0 := by
    apply supported_zero ht hp
    intro l hl
    by_contra h
    have e' : (B.erase l).card.choose 2 ≤ finrank K (remainder O t B 4) := by
      apply multiple_rank (by simp [ht]) (notMem_erase l _) h
      intro S hs
      obtain ⟨ha,hb⟩ := mem_powersetCard.mp hs
      obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hb
      have hu := em p q (mem_erase.mp (ha (by simp))).2 (mem_erase.mp (ha (by simp))).2
      rw [E_dist hpq] at hu
      exact ⟨_,hu,fun _ _ => rfl⟩
    have hs := hf.sizes
    rw [card_erase_of_mem hl] at e'
    have hh : 15 ≤ (B.card-1).choose 2 := Nat.choose_le_choose 2 (by omega : 6 ≤ B.card-1)
    have := hf.large
    omega
  rw [hz,sub_zero] at he
  exact he

set_option maxHeartbeats 1200000 in
theorem plane_of_square [CharZero K] (ht : t ∉ B) (hf : Flat B (remainder O t B 4))
    (hy : piv Y = good t B 2) (hh : ∀ x ∈ Y, Homog 2 x) (ho : PairingIn Y Y O) :
    ∃ c : Fin n → K, ∀ i j, (z K i + c i • z K t) ⋄ (z K j + c j • z K t) ∈ Y := by
  obtain ⟨D,hp,hq⟩ := Y_lifts hy hh (fun _ => 0)
  have hd (i) : linked B i D O := fun j _ k _ l _ =>
    exchange ht ho _ D hp hq i j k l
  simp only [zero_smul,add_zero] at hq
  have hD (i) : D i i=0 := by
    have h : E K i i - D i i ∈ Y := hq i i
    rw [E_same,zero_sub] at h
    exact unique_pure hy (hp i i) ((Submodule.neg_mem_iff _).mp h)
  have hs (i j) : D i j=D j i := by
    apply sub_eq_zero.mp
    apply unique_pure hy (pure_sub (hp i j) (hp j i))
    have e := Y.sub_mem (hq j i) (hq i j)
    rwa [sqMul_comm (z K j),sub_sub_sub_cancel_left] at e
  have hz := free_vanish ht hf hp (fun i hi => link_remainder ht hp (hd i) (.inl hi)) hD hs
  have hfree (i) (hi : i ∈ B) (j) (hj : j ∈ B) : E K i j ∈ Y := by
    simpa only [hz i hi j hj,sub_zero] using hq i j
  have h (i) : ∃ a : K, ∀ j ∈ B, (z K i + a • z K t) ⋄ z K j ∈ Y := by
    by_cases hit : i=t
    · subst i
      exact ⟨-1,fun j _ => by simp⟩
    by_cases hi : i ∈ B
    · exact ⟨0,fun j hj => by simpa using hfree i hi j hj⟩
    have hB := hf.sizes
    obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0 < B.card)
    refine ⟨-alpha D t i k,?_⟩
    intro j hj
    have e := hq i j
    rw [nonfree_value ht hf hi hit hp (link_remainder ht hp (hd i) (.inr hz)) hz hj hk] at e
    rw [map_add sqMul,LinearMap.add_apply,map_smul sqMul,LinearMap.smul_apply,neg_smul,← sub_eq_add_neg]
    exact e
  choose c hc using h
  exact ⟨c,finish_plane ht hf hy hh ho c hc hfree⟩


theorem actual_four [CharZero K] {P : Parent K n}
    (ht : t ∉ B) (hf : Flat B (remainder O t B 4))
    (hy : piv (imageY P) = good t B 2) (ho : PairingIn (imageY P) (imageY P) O) :
    localX P 4 ≤ O := by
  obtain ⟨c,hq⟩ := plane_of_square ht hf hy (homog_map _) ho
  choose a ha using fun g => cell_decomp P g t c
  have h (i j : Cell n) : cell P i ⋄ cell P j ∈ imageY P := by
    have he := plane_square hq (ha i) (ha j)
    have hz : z K t ⋄ z K t = 0 := E_same
    rw [map_sub sqMul,LinearMap.sub_apply,map_sub,map_smul,sqMul_comm (cell P i) (z K t),map_smul sqMul,
      LinearMap.smul_apply,map_sub,map_smul,hz,smul_zero,sub_zero] at he
    have h' (g f : Cell n) : a g • (z K t ⋄ cell P f) ∈ imageY P := by
      by_cases hh : a g=0
      · simp [hh]
      exact (imageY P).smul_mem _ (axis_forces hq a ha g hh f)
    exact ((imageY P).sub_mem_iff_left (h' j i)).mp (((imageY P).sub_mem_iff_left (h' i j)).mp he)
  exact quartics fun a b c d => ho _ (h a b) _ (h c d)

end Star

end PermAllN.Wave93B

