module

public import PermExit1P2.GDirectionCoeff
public import PermExit1P2.GBase
public import PermExit1.F3Direction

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

theorem gradeRank (Y : Space K m j) : finrank K (graded Y) = finrank K Y :=
  (Y.equivMapOfInjective _ embedLayer_injective).finrank_eq.symm

theorem gradeProduct (X : Space K m 1) (Y : Space K m j) :
    graded (map₂ (mult K m 1 j) X Y) = map₂ sqMul (graded X) (graded Y) := by
  apply le_antisymm
  · apply map_le_iff_le_comap.mpr
    apply map₂_le.mpr
    intro x hx y hy
    change embedLayer (layerMul y x) ∈ map₂ sqMul (graded X) (graded Y)
    rw [embedLayer_layerMul,sqMul_comm]
    exact apply_mem_map₂ sqMul (show embedLayer x ∈ graded X from ⟨_,hx,rfl⟩)
      (show embedLayer y ∈ graded Y from ⟨_,hy,rfl⟩)
  · apply map₂_le.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_,apply_mem_map₂ (mult K m 1 j) hx hy,(embedLayer_layerMul y x).trans (sqMul_comm _ _)⟩

theorem gradeEmpty (i : Fin m) (y : Layer K m j) :
    emptyPart K i (embedLayer y) = embedLayer (away K j i y) := by
  funext S
  by_cases h : i ∈ S <;> simp [away,emptyPart,peel_apply,directionMask,h]

theorem gradeAbsent (i : Fin m) (Y : Space K m j) :
    (graded Y).map (emptyPart K i) = graded (absentImage Y i) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(gradeEmpty i x).symm⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,gradeEmpty i x⟩

theorem gradeZero (i : Fin m) (y : Layer K m j) :
    present K i (embedLayer y) = 0 ↔ wordProject K j i y = 0 := by
  constructor
  · intro h
    apply embedLayer_injective
    rw [map_zero]
    funext S
    rw [directionMask]
    by_cases e : i ∈ S
    · have a := congrFun h (S.erase i)
      rw [ite_eq_left e]
      simpa [present,peel_apply,insert_erase e] using a
    rw [ite_eq_right e]
    rfl
  · intro h
    funext S
    rw [present,peel_apply]
    split
    · have a := congrArg (fun z => embedLayer z (S ∪ {i})) h
      rw [directionMask,ite_eq_left (mem_union_right _ (mem_singleton_self _)),map_zero] at a
      exact a
    · rfl

theorem gradeKernel (i : Fin m) (Y : Space K m j) :
    graded Y ⊓ LinearMap.ker (present K i) = graded (piece Y i false) := by
  apply le_antisymm
  · rintro _ ⟨⟨y,hy,rfl⟩,h⟩
    exact ⟨y,⟨hy,(gradeZero i y).mp h⟩,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    have h : y ∈ Y ∧ wordProject K j i y = 0 := hy
    exact ⟨⟨y,h.1,rfl⟩,(gradeZero i y).mpr h.2⟩

theorem gradeBottom (i : Fin m) (Y : Space K m j) :
    absent (present K i) (emptyPart K i) (graded Y) = graded (piece Y i false) := by
  rw [absent,gradeKernel]
  have e (y : Layer K m j) (hy : y ∈ piece Y i false) :
      emptyPart K i (embedLayer y) = embedLayer y := by
    have h : y ∈ Y ∧ wordProject K j i y = 0 := hy
    simp [gradeEmpty,away,h.2]
  apply le_antisymm
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,hy,(e y hy).symm⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,⟨_,hy,rfl⟩,e y hy⟩

theorem gradeTop (i : Fin m) (Y : Space K m j) :
    dim ((graded Y).map (present K i)) = dim (piece Y i true) := by
  have a := rankOfMap (present K i) (graded Y)
  rw [gradeKernel] at a
  unfold dim at a
  rw [gradeRank,gradeRank] at a
  exact add_right_cancel (a.trans (pieceSplit Y i).symm)

end Perm86.P2.Ground
