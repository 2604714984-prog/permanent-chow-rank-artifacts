module

public import PermExit1P2.SameDirection
public import PermExit1.Square

@[expose] public section
noncomputable section
namespace Perm86.P2.Ground
open Finset Module Submodule
open PermExit1 (Sq embedLayer embedLayer_apply embedLayer_layerMul embedLayer_sub embedLayer_ne
  embedLayer_injective layerMul sqMul sqMul_comm sqMul_singleton sqMul_assoc unit)
universe u
variable {K : Type u} [Field K] {m j s b : ℕ}

theorem directionMask (i : Fin m) (y : Layer K m j) (S : Finset (Fin m)) :
    embedLayer (wordProject K j i y) S = if i ∈ S then embedLayer y S else 0 := by
  by_cases h : S.card = j <;> simp [embedLayer_apply,h,wordProject]

theorem directionSite (i : Fin m) (x : Layer K m 1) : embedLayer x {i} = site x i :=
  embedLayer_sub x ⟨{i},card_singleton i⟩

theorem siteFromZero (i : Fin m) (x : Layer K m 1) (hx : wordProject K 1 i x = 0) :
    site x i = 0 := by
  have h := congrArg (fun z => embedLayer z {i}) hx
  rw [directionMask,ite_eq_left (mem_singleton_self i),directionSite,map_zero] at h
  exact h

theorem directionSum (x : Layer K m 1) (y : Layer K m j) (S : Finset (Fin m)) :
    embedLayer (layerMul y x) S = ∑ t ∈ S, site x t * embedLayer y (S.erase t) := by
  rw [embedLayer_layerMul,sqMul_comm,sqMul_singleton _ _ (embedLayer_ne x)]
  simp_rw [directionSite]

theorem directionComm (i : Fin m) (x : Layer K m 1) (hx : site x i = 0) (y : Layer K m j) :
    wordProject K (j+1) i (layerMul y x) = layerMul (wordProject K j i y) x := by
  apply embedLayer_injective
  funext S
  rw [directionMask,directionSum,directionSum]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    apply sum_congr rfl
    intro t _
    by_cases e : i = t
    · subst t
      rw [hx,zero_mul,zero_mul]
    rw [directionMask,ite_eq_left (mem_erase.mpr ⟨e,hi⟩)]
  rw [ite_eq_right hi]
  symm
  apply sum_eq_zero
  intro t _
  rw [directionMask,ite_eq_right (fun h => hi (mem_erase.mp h).2),mul_zero]

theorem directionStrip (i : Fin m) (x : Layer K m 1) (hx : site x i ≠ 0) (y : Layer K m j)
    (hy : wordProject K j i y = 0) (hz : wordProject K (j+1) i (layerMul y x) = 0) :
    y = 0 := by
  have kill (S : Finset (Fin m)) (hi : i ∈ S) : embedLayer y S = 0 := by
    rw [← ite_eq_left (t := embedLayer y S) (e := (0:K)) hi,← directionMask,hy,map_zero]
    rfl
  funext S
  change y S = 0
  rw [← embedLayer_sub y S]
  by_cases hi : i ∈ S.val
  · exact kill _ hi
  have h := congrArg (fun z => embedLayer z (insert i S.val)) hz
  rw [directionMask,ite_eq_left (mem_insert_self _ _),directionSum,
    sum_insert hi,erase_insert hi,map_zero] at h
  have h0 : ∑ t ∈ S.val, site x t * embedLayer y ((insert i S.val).erase t) = 0 := by
    apply sum_eq_zero
    intro t ht
    rw [kill _ (mem_erase.mpr ⟨fun e => hi (e.symm ▸ ht),mem_insert_self _ _⟩),mul_zero]
  rw [h0,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hx

end Perm86.P2.Ground
