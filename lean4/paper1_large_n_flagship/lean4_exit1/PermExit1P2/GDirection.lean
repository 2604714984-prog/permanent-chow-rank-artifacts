module

public import PermExit1P2.GDirectionPowers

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

variable [CharZero K]

theorem gradeLadder (X : Space K m 1) (Y : Space K m s) (j : ℕ) :
    multiples (graded X) (graded Y) j = graded (ladder (bridge K m) X Y j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [multiples,ih,ladder]
    exact (gradeProduct X _).symm

theorem gradeStep (w : CommonNode (bridge K m) s b) (j : ℕ) (hj : j < b) :
    map₂ sqMul (graded w.X) (graded (w.Y j)) ≤ graded (w.Y (j+1)) := by
  rw [← gradeProduct]
  apply Submodule.map_mono
  exact map₂_le.mpr (w.inc j hj)

theorem directionPowers (w : CommonNode (bridge K m) s b) (i : Fin m)
    (active : activeSite w i) (j : ℕ) (hj : j < b) :
    dim (w.tower i j) ≤ dim (piece (w.Y (j+1)) i true) ∧
    dim (absentImage (w.Y (j+1)) i)+dim (w.kernelTower i (j+1))+dim (w.tower i j) ≤
      dim (piece (w.Y (j+1)) i false)+dim (w.tower i (j+1))+dim (piece (w.Y (j+1)) i true) := by
  obtain ⟨c,hc,hd,he,hs⟩ := activeAxis i w.X active
  obtain ⟨lower,_,upper⟩ := PermExit1.F3.sameDirPow10 i (fun k => graded (w.Y k)) (graded w.X)
    c hj (gradeStep w) hc hd
  have bottom (k : ℕ) : Bpart i (fun l => graded (w.Y l)) k = graded (piece (w.Y k) i false) :=
    gradeBottom i (w.Y k)
  have tower (k : ℕ) :
      accumulated (PermExit1.F3.pure {i} (graded w.X))
        (Bpart i (fun l => graded (w.Y l)) 0) c k = graded (w.tower i k) := by
    rw [axisPowers _ _ _ c he hs,bottom]
    exact gradeLadder _ _ _
  have kt : multiples (PermExit1.F3.pure {i} (graded w.X))
      (Bpart i (fun l => graded (w.Y l)) 0) (j+1) = graded (w.kernelTower i (j+1)) := by
    rw [gradePure,bottom]
    exact gradeLadder _ _ _
  rw [tower] at lower
  rw [tower,tower,kt,bottom,gradeAbsent] at upper
  have ht := gradeTop i (w.Y (j+1))
  have hl := dim_mono lower
  rw [ht] at hl
  constructor
  · unfold dim at hl
    rw [gradeRank] at hl
    exact hl
  rw [← ht]
  unfold dim
  rw [gradeRank,gradeRank,gradeRank,gradeRank,gradeRank] at upper
  exact_mod_cast upper

theorem direction (K : Type u) [Field K] [CharZero K] (m : ℕ) :
    P2DirectionInterface (bridge K m) where
  comm _ i x hx := directionComm i x (siteFromZero i x hx)
  strip _ i x hx := directionStrip i x hx
  sameDirPow10 w i _ _ := directionPowers w i

end Perm86.P2.Ground
