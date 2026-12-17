module

public import PermExit1P2.GOpening

@[expose] public section
noncomputable section
namespace Perm86.P2
open Finset Module Submodule Initial Real
universe u
variable {n : ℕ} {K : Type u} [Field K] [CharZero K]
    {L : Parent K n} {n2 : 2 ≤ n}

open Ground

theorem bigHead29 (hn : start.{u} ≤ n) (A : LocalInput (bridge K n) L n2) :
    (Test2 L → SmallAll A) ∧ (¬Test2 L →
      density A.Y_in-(chosen n hn).coarse.caps.big*log n/n ≤ density (A.image A.Y_in)) := by
  have h := validChoice n hn
  have c := columns L n2
  exact Link.coarseAt (chosen n hn) h.1 h.2.2.2.1 A c (slices c) (rings K) (coefficients K n)
    (nested L n2) (Ground.product K n) (grading K n) (odd A)

end Perm86.P2
