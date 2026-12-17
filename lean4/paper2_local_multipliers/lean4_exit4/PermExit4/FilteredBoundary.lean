module
public import PermExit4.ComplexMaps

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K J A : Type*} [Field K] [Fintype J] [DecidableEq J] [Fintype A] [LinearOrder A]
  {b : A → Finset J} {c : A → K} {k : ℕ}

/-- Direct sum decomposition inside the filtered middle term, in wedge coordinates. -/
theorem short_direct_sum [CharZero K] (hp : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hk : 0 < k) (hs : ∀ i, 2*k = (b i).card) :
    (middle A J K (k+1) ⊓ LinearMap.ker (dOne (repeatOps b c)) =
      LinearMap.range (dTwo (repeatOps b c) (k+1)) ⊔ centers b c k) ∧
    Disjoint (LinearMap.range (dTwo (repeatOps b c) (k+1))) (centers b c k) := by
  rw [dTwo_image]
  refine ⟨le_antisymm ?_ (sup_le ?_ ?_),?_⟩
  · intro g hg
    obtain ⟨v,⟨hv,hg'⟩,_⟩ := short_normal_form hp hk hs g (fun i => hg.1 i (Set.mem_univ _)) hg.2
    exact Submodule.mem_sup.mpr ⟨g-v,hg',v,hv,sub_add_cancel _ _⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,j,x,hx,rfl⟩
    rw [Nat.add_sub_cancel] at hx
    refine ⟨?_,?_⟩
    · intro a _
      have h (i j : A) : (Pi.single i (block (b j) (c j) x) : A → Words J K) a ∈ low J K (k+1) := by
        rw [Pi.single_apply]
        split
        · exact block_low _ _ hx
        · simp
      exact Submodule.sub_mem _ (h i j) (h j i)
    · rw [SetLike.mem_coe,LinearMap.mem_ker,pairRel,map_sub,dOne_single,dOne_single]
      exact sub_eq_zero.mpr (block_comm _ _ _ _ _)
  · intro v hv
    refine ⟨fun i hi => (central_iff.mp (hv i hi)).1, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, dOne_apply]
    exact sum_eq_zero fun i _ => central_cycle (hv i (Set.mem_univ _))
  · apply disjoint_iff.mpr
    apply bot_unique
    intro v hv
    change v = 0
    funext i
    exact (central_iff.mp (hv.2 i (Set.mem_univ _))).2.1.symm.trans (boundary_level hp hv.1 i)

/-- A scalar functional cannot generally have the differential image as its entire kernel. -/
theorem scalar_kernel_gap (L : Words (Fin 3) K →ₗ[K] K) (h : L (z K ∅) = 1) :
    ∃ v ∈ low (Fin 3) K 3, L v = 0 ∧
      v ∉ LinearMap.range (block (univ : Finset (Fin 3)) (2 : K)) := by
  let a := L (z K {0})
  refine ⟨z K {0} - a • z K ∅, Submodule.sub_mem _ (low_z (by simp))
    (Submodule.smul_mem _ _ (low_z (by simp))),by simp [h,a],?_⟩
  rintro ⟨x,hx⟩
  have hv (T : Finset (Fin 3)) (ht : T.card = 2) :
      (if 0 ∈ T then (1 : K) else 0) - a = 0 := by
    have e := congrArg (fun v => evaluateCube v T) hx
    simp only [block,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.id_apply,map_sub,map_sum,map_smul,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
      cube_coordinate,smul_eq_mul] at e
    rw [← sum_filter, show univ.filter (fun j => j ∈ T) = T by ext; simp,
      sum_const, ht, two_smul] at e
    simpa [evaluateCube, two_mul] using e.symm
  have h1 := hv {0,1} (by decide)
  have h2 := hv {1,2} (by decide)
  simp at h2
  simp [h2] at h1

/-- Normalized weights on ordered color tables, before aggregating equal images. -/
theorem repeated_normalized [CharZero K] [Nonempty J] {V : Type*}
    [AddCommGroup V] [Module K V] {m : ℕ} {P : V} {F : J → V} {c : J → K}
    (hc : ∑ j, c j • liftPoint K F j = ((m : K), P)) :
    let w := fun y : Fin m → J => (m.factorial : K)⁻¹ * colorWeight c univ y
    (∑ y, w y) = 1 ∧ ∀ i y, ∑ j, w (Function.update y i j) •
      residual F P (Function.update y i j) = 0 := by
  have h := repeated_pool hc
  have nz : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
  constructor
  · rw [← mul_sum,sampling_mass h,inv_mul_cancel₀ nz]
  · intro i y
    simp only [mul_smul,← Finset.smul_sum,h.2.2.2 i y,smul_zero]

end PermExit4
