module

public import PermExit1P2.GDirectionAxis

@[expose] public section
noncomputable section
namespace Perm86.P2.Ground
open Finset Module Submodule
open PermExit1 (Sq embedLayer embedLayer_apply embedLayer_layerMul embedLayer_sub embedLayer_ne
  embedLayer_injective layerMul sqMul sqMul_comm sqMul_singleton sqMul_assoc unit)
universe u
variable {K : Type u} [Field K] {m j s b : ℕ}
open PermExit1.F3 (graded Ambient pure pure_zero emptyPart present peel_apply absent
  Bpart multiples accumulated repeated)

theorem commuteRepeated (z c x : Sq K (Fin m)) (a : ℕ) :
    sqMul z (repeated c x a) = repeated c (sqMul z x) a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [repeated,← sqMul_assoc,sqMul_comm z c,sqMul_assoc,ih,repeated]

theorem containRepeated (B D E : Ambient K m) (c : Sq K (Fin m)) (hd : D ≤ E) (hc : c ∈ E)
    (j : ℕ) : accumulated D B c j ≤ multiples E B j := by
  have h (k : ℕ) : multiples D B k ≤ multiples E B k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact map₂_le_map₂ hd ih
  apply span_le.mpr
  rintro _ ⟨n,a,x,rfl,hx,rfl⟩
  induction a with
  | zero => exact h n hx
  | succ a ih => exact apply_mem_map₂ sqMul hc ih

theorem spanRepeated (B D E : Ambient K m) (c : Sq K (Fin m))
    (h : ∀ y ∈ E, ∃ z ∈ D, ∃ t : K, y = z + t • c)
    (j : ℕ) : multiples E B j ≤ accumulated D B c j := by
  induction j with
  | zero =>
    intro x hx
    exact subset_span ⟨0,0,x,rfl,hx,rfl⟩
  | succ j ih =>
    apply map₂_le.mpr
    intro y hy x hx
    have hu := ih hx
    clear hx
    obtain ⟨z,hz,t,rfl⟩ := h y hy
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨n,a,v,eq,hv,rfl⟩ := hu
      rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,commuteRepeated]
      apply Submodule.add_mem
      · exact subset_span ⟨n+1,a,_,by omega,apply_mem_map₂ sqMul hz hv,rfl⟩
      · apply Submodule.smul_mem
        exact subset_span ⟨n,a+1,v,by omega,hv,rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ p q => rw [map_add]; exact Submodule.add_mem _ p q
    | smul _ _ _ p => rw [map_smul]; exact Submodule.smul_mem _ _ p

theorem axisPowers (B : Ambient K m) (X : Space K m 1) (i : Fin m) (c : Sq K (Fin m))
    (hc : c ∈ graded (absentImage X i))
    (h : ∀ y ∈ graded (absentImage X i), ∃ z ∈ graded (noSite X i), ∃ t : K, y = z + t • c)
    (j : ℕ) :
    accumulated (PermExit1.F3.pure {i} (graded X)) B c j =
      multiples (graded (absentImage X i)) B j := by
  rw [gradePure]
  exact le_antisymm (containRepeated B _ _ c (Submodule.map_mono (absentSub X i)) hc j)
    (spanRepeated B _ _ c h j)

end Perm86.P2.Ground
