module

public import PermExit1P2.GProduct
public import PermExit1.F3Absorption
public import PermExit1P2.TallTower
public import PermExit1P2.TinyAlgebra

@[expose] public section
noncomputable section
namespace Perm86.P2.Ground
open Finset Module Submodule
universe u
variable {K : Type u} [Field K] {n j s k : ℕ}

theorem gradedMul (V : Space K n k) (W : Space K n s) :
    PermExit1.F3.graded (map₂ (mult K n k s) V W) =
      PermExit1.F3.convolve (PermExit1.F3.graded V) (PermExit1.F3.graded W) := by
  rw [PermExit1.F3.convComm]
  apply le_antisymm
  · apply map_le_iff_le_comap.mpr
    apply map₂_le.mpr
    intro x hx y hy
    rw [mem_comap]
    change PermExit1.embedLayer (PermExit1.layerMul y x) ∈ _
    rw [PermExit1.embedLayer_layerMul]
    exact apply_mem_map₂ _ ⟨_,hy,rfl⟩ ⟨_,hx,rfl⟩
  · apply map₂_le.mpr
    rintro _ ⟨y,hy,rfl⟩ _ ⟨x,hx,rfl⟩
    exact ⟨_,apply_mem_map₂ (mult K n k s) hx hy,PermExit1.embedLayer_layerMul y x⟩

theorem zeroth :
    PermExit1.embedLayer (fun _ : Word n 0 => (1:K)) = PermExit1.unit K ∅ := by
  funext S
  simp [PermExit1.embedLayer_apply,PermExit1.unit]

def grading (K : Type u) [Field K] [CharZero K] (n : ℕ) : Tall.Grading (bridge K n) where
  embed _ := PermExit1.embedLayer
  inj _ := PermExit1.embedLayer_injective
  conv := PermExit1.F3.convolve
  power := PermExit1.F3.slotPower
  comm := PermExit1.F3.convComm
  assoc := PermExit1.F3.convAssoc
  mono h _ := map₂_le_map₂_left h
  mul _ _ := gradedMul
  unit := span K {fun _ => 1}
  base V := by
    rw [map_span,Set.image_singleton,zeroth]
    rfl
  left := PermExit1.F3.slotPowerZero
  step := PermExit1.F3.slotSucc

variable [CharZero K] {L : Parent K n} {n2 : 2 ≤ n}

theorem imageOp (L : Parent K n) (j : ℕ) :
    (grading K n).gr ((bridge K n).phi L j) =
      (PermExit1.opSpace K n j).map (PermExit1.slotMap L) := by
  change ((if h : j ≤ n then PermExit1.Phi L j h else ⊥).map PermExit1.embedLayer) = _
  split
  · rename_i hj
    apply le_antisymm
    · rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a.val,a.property,(PermExit1.embed_phi L j hj a).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,⟨⟨x,hx⟩,rfl⟩,PermExit1.embed_phi L j hj _⟩
  · rename_i hj
    rw [Submodule.map_bot]
    apply le_antisymm bot_le
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_bot]
    funext S
    exact PermExit1.slotMap_support L ⟨x,hx⟩ S (by have := card_le_univ S; simp at this; omega)

theorem generated (L : Parent K n) (j : ℕ) :
    (grading K n).gr ((bridge K n).phi L j) =
      (grading K n).power ((grading K n).gr ((bridge K n).phi L 1)) j := by
  rw [imageOp,imageOp]
  change _ = PermExit1.F3.slotPower _ _
  rw [← PermExit1.F3.physicalPowers]
  unfold PermExit1.opSpace
  rw [MvPolynomial.homogeneousSubmodule_one_pow]

theorem laws (A : LocalInput (bridge K n) L n2) : Tiny.AlgebraLaws A := by
  let g := grading K n
  have eq {d : ℕ} (V W : Space K n d) (e : g.gr V = g.gr W) : V = W :=
    Submodule.map_injective_of_injective (g.inj d) e
  constructor
  · intro Y
    apply eq
    rw [g.mulEq,generated]
    exact g.left _ _
  · intro j
    apply eq
    rw [g.mulEq,generated L j,generated L (j+1)]
    exact (g.step _ _).symm
  · intro j R Y
    apply eq
    rw [g.mulEq,g.mulEq,g.mulEq,g.mulEq,g.assoc]
  · intro j R Y
    apply eq
    unfold LocalInput.image
    rw [g.mulEq,g.mulEq,g.mulEq,g.mulEq,g.assoc]

end Perm86.P2.Ground
