module
public import PermAllN.Wave93B.Cells

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

def plane (K : Type*) [Field K] (t : Fin n) (c : Fin n → K) :=
  Submodule.span K (Set.range fun i => z K i + c i • z K t)

theorem plane_square {c : Fin n → K} {Y : Submodule K (V K n)}
    (hq : ∀ i j, (z K i + c i • z K t) ⋄ (z K j + c j • z K t) ∈ Y)
    {x y} (hx : x ∈ plane K t c) (hy : y ∈ plane K t c) : x ⋄ y ∈ Y := by
  have h (i : Fin n) : plane K t c ≤ Y.comap (sqMul (z K i + c i • z K t)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hq i j
  have hs : plane K t c ≤ Y.comap (sqMul y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact show y ⋄ _ ∈ Y by rw [sqMul_comm];exact h j hy
  rw [sqMul_comm]
  exact hs hx

theorem cell_decomp (P : Parent K n) (g : Cell n) (t : Fin n) (c : Fin n → K) :
    ∃ a : K, cell P g - a • z K t ∈ plane K t c := by
  have h : cell P g = ∑ i, P i g • z K i := by
    funext S
    rw [Finset.sum_apply]
    by_cases he : S.card=1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp he
      simp [cell,slotMap_X,z,unit]
    have h' : cell P g S = 0 := Classical.byContradiction fun e =>
      he (homog_map _ _ (cell_mem P g) _ e)
    have hs (i : Fin n) : S ≠ {i} := by rintro rfl;exact he (card_singleton _)
    simp [z,unit,hs,h']
  refine ⟨-(∑ i, P i g * c i),?_⟩
  rw [neg_smul,sub_neg_eq_add,h,sum_smul,← sum_add_distrib]
  apply Submodule.sum_mem
  intro i _
  rw [mul_smul,← smul_add]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem cancel_scalar {Y : Submodule K (V K n)} {a : K} {v}
    (ha : a ≠ 0) (h : a • v ∈ Y) : v ∈ Y := by
  simpa only [smul_smul,inv_mul_cancel₀ ha,one_smul] using Y.smul_mem a⁻¹ h

variable [CharZero K]

theorem axis_forces {P : Parent K n} {c : Fin n → K}
    (hq : ∀ i j, (z K i + c i • z K t) ⋄ (z K j + c j • z K t) ∈ imageY P)
    (a : Cell n → K) (ha : ∀ g, cell P g - a g • z K t ∈ plane K t c)
    (g : Cell n) (hg : a g ≠ 0) :
    ∀ f : Cell n, z K t ⋄ cell P f ∈ imageY P := by
  let Y := imageY P
  have hz : z K t ⋄ z K t = 0 := by simp [z,sqMul_basis,mulBasis]
  have e (i j : Cell n) : cell P i ⋄ cell P j - a j • (z K t ⋄ cell P i) -
      a i • (z K t ⋄ cell P j) ∈ Y := by
    have he := plane_square hq (ha i) (ha j)
    rw [map_sub sqMul,LinearMap.sub_apply,map_sub,map_smul,sqMul_comm (cell P i) (z K t),map_smul sqMul,
      LinearMap.smul_apply,map_sub,map_smul,hz,smul_zero,sub_zero] at he
    exact he
  have ht' : z K t ⋄ cell P g ∈ Y := by
    have h := Y.sub_mem (same P g g (.inl rfl)) (e g g)
    rw [← sub_add_eq_sub_sub,sub_sub_cancel,← add_smul] at h
    exact cancel_scalar (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hg) h
  have iff' (f : Cell n) (h : cell P g ⋄ cell P f ∈ Y) : z K t ⋄ cell P f ∈ Y :=
    cancel_scalar hg ((Y.sub_mem_iff_right (Y.sub_mem h (Y.smul_mem _ ht'))).mp (e g f))
  have near (f : Cell n) (h : g.1=f.1 ∨ g.2=f.2) := iff' f (same P g f h)
  intro f
  apply iff'
  have hh := Y.add_mem (e (g.1,f.2) (f.1,g.2)) (Y.smul_mem (a (g.1,f.2)) (near (f.1,g.2) (.inr rfl)))
  rw [sub_add_cancel] at hh
  have hu := Y.add_mem hh (Y.smul_mem (a (f.1,g.2)) (near (g.1,f.2) (.inl rfl)))
  rw [sub_add_cancel] at hu
  exact (Y.sub_mem_iff_left hu).mp (cross P g f)


theorem actual_plane {P : Parent K n} {c : Fin n → K}
    (hq : ∀ i j, (z K i + c i • z K t) ⋄ (z K j + c j • z K t) ∈ imageY P)
    (ht : t ∉ B) (hb : B.card=8) (hy : piv (imageY P) = good t B 2)
    (hc : ∀ i, z K i + c i • z K t ∈ localX P 1) :
    localX P 1 ≤ plane K t c := by
  choose a ha using fun g => cell_decomp P g t c
  apply cells1
  intro g
  by_cases h : a g=0
  · simpa [h] using ha g
  have he := cells1 (U := (imageY P).comap (sqMul (z K t))) (axis_forces hq a ha g h)
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < B.card)
  have hti : t ≠ i := fun e => ht (e.symm ▸ hi)
  have hm : z K t ⋄ (z K i + c i • z K t) ∈ imageY P := he (hc i)
  have hz : z K t ⋄ z K t = 0 := by simp [z,sqMul_basis,mulBasis]
  rw [map_add,map_smul,hz,smul_zero,add_zero,sqMul_basis,mulBasis,
    ite_eq_left (by simp [hti]),singleton_union] at hm
  have hp : Supported t B 2 (unit K {t,i}) := by
    intro S hS
    have e : S={t,i} := Classical.byContradiction fun e => hS (by simp [unit,e])
    subst S
    exact mem_image.mpr ⟨{i},mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hi,card_singleton _⟩,rfl⟩
  have e := congrFun (unique_pure hy hp hm) {t,i}
  simp [unit] at e

theorem actual_cube {P : Parent K n} {A O : Submodule K (V K n)}
    (ht : t ∉ B) (hb : B.card=8) (hg : piv A = good t B 1)
    (ha : A ≤ localX P 1) (hy : piv (imageY P) = good t B 2)
    (ho : ∀ x ∈ A, ∀ q ∈ imageY P, x ⋄ q ∈ O)
    (hd : finrank K (remainder O t B 3) < 6) :
    localX P 3 ≤ O := by
  obtain ⟨c,hc,hq⟩ := one_rigid ht hb hg
    (fun x h => homog_map _ _ (ha h)) hy (homog_map _) ho hd
  have hs := actual_plane hq ht hb hy (fun i => ha (hc i))
  have hs' : plane K t c ≤ A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hc i
  have hy' : localX P 2 ≤ imageY P := cells2 (fun g f =>
    plane_square hq (hs (cell_mem _ g)) (hs (cell_mem _ f)))
  exact cells_next (a:=2) fun g _ h => ho _ (hs' (hs (cell_mem _ g))) _ (hy' h)

end Star

end PermAllN.Wave93B

