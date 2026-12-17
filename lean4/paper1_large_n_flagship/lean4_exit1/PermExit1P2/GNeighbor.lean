module

public import PermExit1P2.GNeighborMean
public import PermExit1P2.GNeighborRank
public import PermExit1P2.GDirectionCoeff

@[expose] public section
noncomputable section
namespace Perm86.P2.Ground
open Finset Module Submodule Starting
open _root_.Perm86.P2.Lex
open PermExit1.F3 (cost den)

universe u
variable {K : Type u} [Field K] [CharZero K] {n m s j : ℕ} {R P : Flags n}

theorem adjacentLoss (X : Space K m 1) (Y : Space K m j) (hu : j < m) :
    dim Y/m.choose j ≤ dim (PermExit1.Bridge.product Y X)/m.choose (j+1) +
      avgDefect X (adjacentSize m j)/(adjacentSize m j) := by
  let q := adjacentSize m j
  have hg : (0 < q ∧ q ≤ m) ∧ (m = 2*j+q ∨ 2*j+2 = m+q) := by
    unfold q adjacentSize
    split <;> omega
  have h := PermExit1.F3.neighbor hg.1 hu hg.2 X Y
  have r : (den Y:ℝ) ≤ ((den (PermExit1.Bridge.product Y X) + cost X q:ℚ):ℝ) := by
    exact_mod_cast h
  rw [Rat.cast_add] at r
  have v := r.trans (add_le_add_right (lossLeDefect X q) _)
  unfold den at v
  push_cast at v
  exact v

theorem readAction (e : Labels R m) (p : P ⊆ R) (hs : P.card+j=s)
    {X : Space K n 1} {Y : Space K n s} {Z : Space K n (s+1)} (a : acts X R Y Z) :
    PermExit1.Bridge.product (Y.map (e.read K p hs)) (e.linear X) ≤
      Z.map (e.read K p (by omega : P.card+(j+1)=s+1)) := by
  apply map₂_le.mpr
  rintro _ ⟨y,hy,rfl⟩ _ ⟨x,hx,rfl⟩
  have t : Avoids x R := fun i hi => Tall.cleanZero hx _ hi (mem_singleton_self i)
  refine ⟨_,a x hx.1 t y hy,?_⟩
  exact (e.readMul p hs x t y).trans ((coefficients K m j _ _).symm)

theorem neighbor {m : ℕ} (X : Space K m 1) (j : ℕ) : Lex.Neighbor X j := by
  intro R P p u h hu Y Z hy a
  obtain ⟨e⟩ := Labels.make R
  have hq : adjacentSize (m-R.card) u ≤ m-R.card := by unfold adjacentSize;split <;> omega
  have d := adjacentLoss (e.linear X) (Y.map (e.read K p h)) hu
  have z := (dim_mono (readAction e p h a)).trans (show
      dim (Z.map (e.read K p (by omega : P.card+(u+1)=j+1))) ≤ dim Z by
    unfold dim
    exact_mod_cast Submodule.finrank_map_le _ _)
  rw [e.dimRead p h hy] at d
  exact d.trans (add_le_add (div_le_div_of_nonneg_right z (by positivity))
    (div_le_div_of_nonneg_right (freeDefect X e hq) (by positivity)))

variable {n2 : 2 ≤ n} {L : Parent K n} {A : LocalInput (bridge K n) L n2}

theorem slices (laws : ColumnLaws (bridge K n) L) : P2SliceInterface A where
  comm _ := directionComm
  strip _ := directionStrip
  contract R i _ := slotContract A R i
  neighbor R P p j u hs hu Y Z hy a := by
    have d := neighbor A.X j R P p u hs hu Y Z hy
      (fun x hx t y hi => by rw [← coefficients K n j];exact a x hx t y hi)
    have r := slotRanks A laws
    unfold matchesRank at r
    simp only [defectMean,totalMean,nullity,r]
    exact d

end Perm86.P2.Ground
