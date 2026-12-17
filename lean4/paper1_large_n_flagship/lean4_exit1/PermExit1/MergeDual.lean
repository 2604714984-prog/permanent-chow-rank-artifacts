module

public import PermExit1.MergePlan
public import PermExit1P3.Adapters

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge
open PermExit1 Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n j : ℕ} {ι : Type v} [Fintype ι]
    {L : ι → Parent K n} {n2 : 2 ≤ n}

open P2
def ortho (k : ℕ) (V : Space K n j) : Space K n k where
  carrier := {x | ∀ y ∈ V, sqMul (embedLayer x) (embedLayer y) univ = 0}
  zero_mem' := by intro y _; simp
  add_mem' := by
    intro x z hx hz y hy
    rw [map_add,map_add,LinearMap.add_apply,Pi.add_apply,hx y hy,hz y hy,add_zero]
  smul_mem' := by
    intro c x hx y hy
    rw [map_smul,map_smul,LinearMap.smul_apply,Pi.smul_apply,hx y hy,smul_zero]

theorem orthoDim (V : Space K n j) {k : ℕ} (h : k+j=n) :
    finrank K V + finrank K (ortho k V) = n.choose k := by
  have hk : k ≤ n := by omega
  obtain rfl : j = n-k := by omega
  let f : P2.Layer K n k →ₗ[K] Dual K V := (top hk).compl₂ V.subtype
  have eq : ortho k V = ker f := by
    ext x
    change (∀ y ∈ V, sqMul (embedLayer x) (embedLayer y) univ = 0) ↔ f x = 0
    constructor
    · intro a
      apply LinearMap.ext
      intro y
      exact (top_eq_mul hk x y.val).trans (a y y.2)
    · intro a y hy
      rw [← top_eq_mul hk]
      exact LinearMap.congr_fun a ⟨y,hy⟩
  obtain ⟨e, he⟩ := top_equiv K hk
  have hs : Function.Surjective f := by
    have he' : Function.Surjective (top (K := K) hk) := he ▸ e.surjective
    exact (dualMap_surjective_of_injective V.injective_subtype).comp he'
  have t := f.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hs,finrank_top,Subspace.dual_finrank_eq,layer_finrank] at t
  rw [eq]; exact t

theorem orthoDensity (V : Space K n j) {k : ℕ} (h : k+j=n) :
    density (ortho k V) = 1 - density V := by
  have a : (dim V + dim (ortho k V)) = (n.choose k:ℝ) := by
    unfold dim; exact_mod_cast orthoDim V h
  have eq : n.choose j = n.choose k := by
    rw [show j = n-k by omega,Nat.choose_symm (by omega)]
  have pos : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  rw [density,density,eq,eq_sub_iff_add_eq,← add_div,add_comm, a, div_self pos.ne']

def prodAt (J : Space K n 2) (Y : Space K n j) : Space K n (j+2) :=
  Submodule.map₂ (Ground.mult K n 2 j) J Y

theorem prodMono (J : Space K n 2) : Monotone (prodAt (j:=j) J) := by
  intro A B h
  exact Submodule.map₂_le.mpr fun _ hx _ hy =>
    Submodule.apply_mem_map₂ _ hx (h hy)

theorem densityMono {Y Z : Space K n j} (le : Y ≤ Z) : density Y ≤ density Z :=
  div_le_div_of_nonneg_right (by unfold dim; exact_mod_cast Submodule.finrank_mono le) (by positivity)

theorem densityCap (Y : Space K n j) : 0 ≤ density Y ∧ density Y ≤ 1 := by
  have a := Submodule.finrank_le Y
  change finrank K Y ≤ finrank K (PermExit1.Layer K (Fin n) j) at a
  rw [layer_finrank] at a
  unfold density dim
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast a) (by positivity)⟩

theorem densityEq (Y : Space K n j) : PermExit1P3.densityIn Y = density Y := by
  unfold PermExit1P3.densityIn density dim
  rw [show finrank K (P2.Layer K n j) = n.choose j from layer_finrank K n j]

theorem reflected (J : Space K n 2) (Y : Space K n j) (hj : j+2 ≤ n) :
    ∃ D : Space K n (n-(j+2)), density D = 1 - density (prodAt J Y) ∧
      density (prodAt J D) ≤ 1 - density Y := by
  let k := n-(j+2)
  let D := ortho k (prodAt J Y)
  refine ⟨D,orthoDensity _ (by omega),?_⟩
  rw [← orthoDensity Y (k:=k+2) (by unfold k; omega)]
  apply densityMono
  apply Submodule.map₂_le.mpr
  intro u hu x hx y hy
  have eq : sqMul (embedLayer x) (embedLayer (layerMul y u)) univ = 0 :=
    hx _ (Submodule.apply_mem_map₂ (Ground.mult K n 2 j) hu hy)
  change sqMul (embedLayer (layerMul x u)) (embedLayer y) univ = 0
  rw [embedLayer_layerMul,sqMul_assoc,sqMul_comm (embedLayer u)]
  rwa [embedLayer_layerMul] at eq

end Perm86.Merge
