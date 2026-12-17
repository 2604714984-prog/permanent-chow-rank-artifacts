module
public import PermAllN.Wave93B.Free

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

theorem fan_wall (ht : t ∉ B) (hf : Flat B U) (hi : i ∉ B) (hit : i ≠ t)
    (hp : ∀ i j, Supported t B 2 (D i j)) (hc : linked B i D U)
    (hz : ∀ j ∈ B, ∀ k ∈ B, D j k=0) (hj : j ∈ B) (hk : k ∈ B)
    (ha : alpha D t i j ≠ alpha D t i k) :
    B.card-2 ≤ finrank K (wall U j) := by
  have hjk : j ≠ k := by rintro rfl;contradiction
  let R := (B.erase j).erase k
  have hr : R.card=B.card-2 := by
    unfold R
    rw [card_erase_of_mem (mem_erase.mpr ⟨hjk.symm,hk⟩),card_erase_of_mem hj];omega
  rw [← hr]
  apply fan_count (t:=t) (i:=j) (j:=k) (by simp [R,ht]) (by simp [R]) (by simp [R])
  intro l hl
  obtain ⟨lk,hl'⟩ := mem_erase.mp hl
  obtain ⟨lj,hb⟩ := mem_erase.mp hl'
  have hx (a) (ha : a ∈ B) (m) (hm : m ∈ B) (hma : m ≠ a) : D i a {t,m}=0 :=
    off_error ht hit ha hf hc _ hm (by grind) hma
  have e := hc j hj k hk l hb
  unfold swapD at e
  rw [hz k hk l hb,hz j hj l hb,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,
    add_zero,add_zero,hit_term ht (hp i j) hk hj hb hjk.symm lk.symm lj.symm
      (fun m hm _ => hx j hj m hm),
    hit_term ht (hp i k) hj hk hb hjk lj.symm lk.symm (fun m hm _ => hx k hk m hm),
    show ({t,k,j,l} : Face n)={t,j,k,l} by ext;simp;tauto,← sub_smul] at e
  refine ⟨cancel_scalar (sub_ne_zero.mpr ha) e,?_⟩
  intro S hs
  exact ite_eq_right (show S ≠ {t,j,k,l} by rintro rfl;simp at hs)

theorem nonfree_const (ht : t ∉ B) (hf : Flat B U) (hi : i ∉ B) (hit : i ≠ t)
    (hp : ∀ i j, Supported t B 2 (D i j)) (hc : linked B i D U)
    (hz : ∀ j ∈ B, ∀ k ∈ B, D j k=0) (hj : j ∈ B) (hk : k ∈ B) :
    alpha D t i j = alpha D t i k := by
  by_contra he
  have hjk : j ≠ k := by rintro rfl;contradiction
  have hs := hf.sizes
  have hl : 0 < ((B.erase j).erase k).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hjk.symm,hk⟩),card_erase_of_mem hj];omega
  obtain ⟨r,hr⟩ := card_pos.mp hl
  obtain ⟨rk,hr'⟩ := mem_erase.mp hr
  obtain ⟨rj,hrB⟩ := mem_erase.mp hr'
  have ha := alpha_wall ht hit (r:=r) (by grind) (.inr hi) hj hk (by grind) (by grind) rj rk hc he
  have hb : B.card-2 ≤ finrank K (wall U r) := by
    by_cases h : alpha D t i r = alpha D t i j
    · exact fan_wall ht hf hi hit hp hc hz hrB hk (by grind)
    exact fan_wall ht hf hi hit hp hc hz hrB hj h
  have := hf.large
  omega

theorem nonfree_value (ht : t ∉ B) (hf : Flat B U) (hi : i ∉ B) (hit : i ≠ t)
    (hp : ∀ i j, Supported t B 2 (D i j)) (hc : linked B i D U)
    (hz : ∀ j ∈ B, ∀ k ∈ B, D j k=0) (hj : j ∈ B) (hk : k ∈ B) :
    D i j = alpha D t i k • E K t j := by
  rw [← nonfree_const ht hf hi hit hp hc hz hj hk,E_dist (by grind : t ≠ j)]
  funext S
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases he : S={t,j}
  · simp [he,alpha,unit]
  rw [unit,ite_eq_right he,mul_zero]
  by_contra h
  obtain ⟨l,hl,rfl⟩ := free_pair ht (hp i j) h
  exact h (off_error ht hit hj hf hc l hl (by grind) (by grind))

end Star

end PermAllN.Wave93B

