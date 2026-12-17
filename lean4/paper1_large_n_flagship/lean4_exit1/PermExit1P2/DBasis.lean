module

public import PermExit1P2.DChart
public import PermExit1P1.Scaling

@[expose] public section
noncomputable section
namespace Perm86.P2.Physical
open Finset Module Submodule Starting
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s j : ℕ} {R P : Flags n}

open Matrix
open _root_.Perm86.P1 (RowBasis independentCols degreeSet degVec)

theorem conjugate {α β : Type} [Fintype α] {v : α → β → ℂ}
    (h : LinearIndependent ℂ v) : LinearIndependent ℂ (fun i j => star (v i j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hz : ∑ i, star (g i) • v i = 0 := by
    funext j
    have a := congrArg star (congrFun hg j)
    simpa [sum_apply,star_sum,mul_comm] using a
  exact star_eq_zero.mp (Fintype.linearIndependent_iff.mp h _ hz i)

def rows (W : Space ℂ m d) : RowBasis m d where
  rows := finrank ℂ W
  entry i A := star ((finBasis ℂ W i).val A)
  independent := conjugate ((finBasis ℂ W).linearIndependent.map' W.subtype
    (LinearMap.ker_eq_bot.mpr W.subtype_injective))

theorem rowSpace (W : Space ℂ m d) : (rows W).matᴴ.mulVecLin.range = W := by
  rw [range_mulVecLin]
  have he : (rows W).matᴴ.col = W.subtype ∘ finBasis ℂ W := by
    funext i A
    change star (star ((finBasis ℂ W i).val A)) = _
    rw [star_star]
    rfl
  rw [he]
  have eq := congrArg (Submodule.map W.subtype) (finBasis ℂ W).span_eq
  rw [Submodule.map_span,← Set.range_comp,map_subtype_top] at eq
  exact eq

theorem rowIndep (W : Space ℂ m d) (I : Finset (Word m d))
    (h : LinearIndepOn ℂ (Tall.col W) (↑I : Set (Word m d))) :
    independentCols (rows W) I := by
  let F : Dual ℂ W →ₗ[ℂ] (Fin (finrank ℂ W) → ℂ) := {
    toFun φ i := φ (finBasis ℂ W i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have inj : Function.Injective F := fun _ _ g => (finBasis ℂ W).ext (congrFun g)
  exact conjugate (h.map' F (LinearMap.ker_eq_bot.mpr inj))

theorem basisInterior (W : Space K m d) (Wc : Space ℂ m d)
    (h : ∀ I : Finset (Word m d), LinearIndepOn K (Tall.col W) (↑I : Set (Word m d)) →
      LinearIndepOn ℂ (Tall.col Wc) (↑I : Set (Word m d)))
    {γ : ℝ} (hw : balanced W γ) :
    (fun _ : Fin m => γ*(m:ℝ)^(d-1)) ∈ interior (convexHull ℝ (degreeSet (rows Wc))) := by
  apply interior_mono (convexHull_mono _ ) hw
  rintro _ ⟨I,hi,rfl⟩
  exact ⟨I,rowIndep Wc I (h I hi),rfl⟩

end Perm86.P2.Physical
