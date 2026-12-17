module

public import PermP4Grassmann.SubpermPlane
public import PermP4Grassmann.Polarization
public import PermP4Grassmann.Target

/-! Identify the full derivative matrices, including repeated-index entries,
and compute the loss of rank on the two subpermanent spaces. -/
@[expose] public section
noncomputable section
namespace PermP4Grassmann
open Finset Matrix LinearMap Module

variable {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι]

/-- The kernel of the one-slot projection on a symmetric matrix is exactly
the symmetric square of the linear kernel. -/
theorem proj_zero_iff (A : Matrix (Cell n) (Cell n) K) (q : Quad K n)
    (hs : ∀ x y, q (x,y) = q (y,x)) :
    (proj A).mulVec q = 0 ↔ q ∈ SymSq A.mulVecLin.ker := by
  constructor
  · intro h
    refine ⟨hs, fun y => mem_ker.mpr ?_⟩
    funext x
    exact (proj_apply_vec A q (x,y)).symm.trans (congrFun h (x,y))
  · intro h
    funext x
    rw [proj_apply_vec]
    exact congrFun (mem_ker.mp (h.2 x.2)) x.1

namespace Blocks

def block (K : Type*) [Field K] (f : ι → Board n) : Matrix (Pair n) ι K :=
  Matrix.of fun x i => tile K (f i) x

theorem coordinate (b : Board n) :
    ∃ x : Pair n, rows x = b.1.val ∧ cols x = b.2.val := by
  obtain ⟨a,c,_,h⟩ := card_eq_two.mp b.1.property
  obtain ⟨d,e,_,k⟩ := card_eq_two.mp b.2.property
  exact ⟨((a,d),(c,e)), h.symm, k.symm⟩

theorem tile_delta {x : Pair n} {b : Board n}
    (h : rows x = b.1.val ∧ cols x = b.2.val) (z : Board n) :
    tile K z x = if b = z then 1 else 0 := by
  simp only [tile,h.1,h.2, Prod.ext_iff, Subtype.ext_iff]

theorem block_inj {f : ι → Board n} (hf : Function.Injective f) :
    Function.Injective (block K f).mulVecLin := by
  classical
  intro u v h
  funext i
  obtain ⟨x,hx⟩ := coordinate (f i)
  simpa [mulVecLin_apply, mulVec, dotProduct, block, tile_delta hx, hf.eq_iff,
    ite_mul] using congrFun h x

theorem block_mem (f : ι → Board n) (u : ι → K) :
    (block K f).mulVecLin u ∈ W₂ K n := by
  have hi : LinearMap.range (block K f).mulVecLin ≤ W₂ K n := by
    rw [range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨f i,rfl⟩
  exact hi (LinearMap.mem_range_self _ _)

/-- Inject the kernel on the coefficient space into the intersection from
Lemma 1. This counts the loss on each side before applying Sylvester. -/
theorem block_rank {f : ι → Board n} (hf : Function.Injective f)
    (A : Matrix (Cell n) (Cell n) K) :
    Fintype.card ι ≤ (proj A * block K f).rank +
      finrank K ↥(W₂ K n ⊓ SymSq A.mulVecLin.ker : Submodule K (Quad K n)) := by
  let B := block K f
  let D := (proj A * B).mulVecLin
  let T := W₂ K n ⊓ SymSq A.mulVecLin.ker
  have hT (v : D.ker) : B.mulVecLin v.val ∈ T := by
    have h := block_mem f v.val
    refine ⟨h, (proj_zero_iff A _ (w_symm h)).mp ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec]
    exact mem_ker.mp v.property
  let L : D.ker →ₗ[K] T := (B.mulVecLin.comp D.ker.subtype).codRestrict T hT
  have hi : Function.Injective L := by
    intro x y e
    exact Subtype.ext (block_inj hf (congrArg Subtype.val e))
  have hd := D.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at hd
  exact hd.ge.trans (Nat.add_le_add_left (finrank_le_finrank_of_injective hi) _)

def opp3 (x : Cell 3) : Board 3 :=
  (⟨{x.1}ᶜ, by simp [card_compl]⟩, ⟨{x.2}ᶜ, by simp [card_compl]⟩)

def opp4 (b : Board 4) : Board 4 :=
  (⟨b.1.valᶜ, by simp [card_compl,b.1.property]⟩,
   ⟨b.2.valᶜ, by simp [card_compl,b.2.property]⟩)

theorem opp3_inj : Function.Injective opp3 := by
  intro x y h
  have he := Prod.mk.inj h
  exact Prod.ext (singleton_injective (compl_injective (congrArg Subtype.val he.1)))
    (singleton_injective (compl_injective (congrArg Subtype.val he.2)))

theorem opp4_inj : Function.Injective opp4 := by
  intro x y h
  have he := Prod.mk.inj h
  exact Prod.ext (Subtype.ext (compl_injective (congrArg Subtype.val he.1)))
    (Subtype.ext (compl_injective (congrArg Subtype.val he.2)))

theorem cover (s : Finset (Fin n)) (i j : Fin n) (hs : s.card ≤ n - 2) (hn : 2 ≤ n) :
    s ∪ {i,j} = univ ↔ s.card = n - 2 ∧ ({i,j} : Finset (Fin n)) = sᶜ := by
  constructor
  · intro h
    have sub : sᶜ ⊆ ({i,j} : Finset (Fin n)) := by
      intro x hx
      exact (mem_union.mp (show x ∈ s ∪ {i,j} by rw [h]; exact mem_univ _)).resolve_left
        (mem_compl.mp hx)
    have h1 := card_le_card sub
    have h2 := card_insert_le i ({j} : Finset (Fin n))
    rw [card_singleton] at h2
    have h3 := card_compl s
    rw [Fintype.card_fin] at h3
    exact ⟨by omega, (eq_of_subset_of_card_le sub (by omega)).symm⟩
  · rintro ⟨_,h⟩
    rw [h, union_compl]

theorem cover3 (i j k : Fin 3) :
    ({i,j,k} : Finset (Fin 3)) = univ ↔ ({j,k} : Finset (Fin 3)) = {i}ᶜ := by
  simpa only [singleton_union,card_singleton,show 3 - 2 = 1 by rfl, true_and,eq_self] using cover {i} j k (by simp) (by decide)

theorem cover4 (i j k l : Fin 4) :
    ({i,j,k,l} : Finset (Fin 4)) = univ ↔
      ({i,j} : Finset (Fin 4)).card = 2 ∧ ({k,l} : Finset (Fin 4)) = {i,j}ᶜ := by
  have h := card_insert_le i ({j} : Finset (Fin 4))
  rw [card_singleton] at h
  simpa only [insert_union, singleton_union] using cover {i,j} k l h (by decide)

theorem target3_factor (K : Type*) [Field K] :
    cat3 (target K 3) = (block K opp3)ᵀ := by
  ext x y
  simp only [cat3, of_apply, target3_entry, cover3, transpose_apply,
    block, tile, rows, cols, opp3]
  rfl

theorem target4_factor (K : Type*) [Field K] :
    cat4 (target K 4) = block K (_root_.id : Board 4 → Board 4) * (block K opp4)ᵀ := by
  ext x y
  simp only [cat4, of_apply, target4_entry, cover4, Matrix.mul_apply, transpose_apply,
    block, id_eq]
  change (if ((rows x).card = 2 ∧ rows y = (rows x)ᶜ) ∧
      ((cols x).card = 2 ∧ cols y = (cols x)ᶜ) then (1:K) else 0) =
    ∑ b : Board 4, tile K b x * tile K (opp4 b) y
  by_cases h : (rows x).card = 2 ∧ (cols x).card = 2
  · let b : Board 4 := (⟨rows x,h.1⟩, ⟨cols x,h.2⟩)
    have e (z : Board 4) : tile K z x = if b = z then 1 else 0 :=
      tile_delta ⟨rfl,rfl⟩ z
    simp only [h.1,h.2,true_and,e,ite_mul,zero_mul,one_mul,sum_ite_eq,
      mem_univ, ↓reduceIte]
    rfl
  · have e (z : Board 4) : tile K z x = 0 := by
      apply ite_eq_right
      rintro ⟨hr,hc⟩
      exact h ⟨hr.symm ▸ z.1.property, hc.symm ▸ z.2.property⟩
    have h0 : ¬(((rows x).card = 2 ∧ rows y = (rows x)ᶜ) ∧
        ((cols x).card = 2 ∧ cols y = (cols x)ᶜ)) := fun z => h ⟨z.1.1,z.2.1⟩
    simp [h0,e]

theorem boards4_card : Fintype.card (Board 4) = 36 := by
  rw [Fintype.card_prod]
  simp only [Two, Fintype.card_finset_len, Fintype.card_fin]
  decide

end Blocks

open Blocks

theorem projected3_rank (B : Matrix (Cell 3) (Cell 3) K)
    (hB : finrank K B.mulVecLin.ker ≤ 3) :
    (cat3 (target K 3) * (proj B)ᵀ).rank = 9 := by
  rw [target3_factor, ← transpose_mul, rank_transpose]
  have hl := block_rank opp3_inj B
  have hu := (proj B * block K opp3).rank_le_card_width
  rw [subperm_plane_three hB, finrank_bot, Nat.add_zero] at hl
  exact (Nat.le_antisymm hu hl).trans (by simp [Cell])

theorem projected4_rank (A B : Matrix (Cell 4) (Cell 4) K)
    (hA : finrank K A.mulVecLin.ker = 4) (hB : finrank K B.mulVecLin.ker = 4) :
    34 ≤ (proj A * cat4 (target K 4) * (proj B)ᵀ).rank := by
  let f : Board 4 → Board 4 := _root_.id
  let X := proj A * block K f
  let Y := proj B * block K opp4
  have hl : 36 ≤ X.rank + 1 := by
    rw [← boards4_card]
    exact (block_rank (f := f) Function.injective_id A).trans
      (Nat.add_le_add_left (subperm_plane_four hA) _)
  have hr : 36 ≤ Y.rank + 1 := by
    rw [← boards4_card]
    exact (block_rank opp4_inj B).trans (Nat.add_le_add_left (subperm_plane_four hB) _)
  have h := rank_mul_ge X Yᵀ
  rw [rank_transpose, boards4_card] at h
  rw [target4_factor, ← Matrix.mul_assoc, Matrix.mul_assoc (proj A * _), ← transpose_mul]
  change 34 ≤ (X * Yᵀ).rank
  omega

end PermP4Grassmann
