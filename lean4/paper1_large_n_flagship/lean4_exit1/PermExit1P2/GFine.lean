module

public import PermExit1P2.GOdd
public import PermExit1P2.GDirection
public import PermExit1P2.DFine
public import PermExit1P2.DModelComplete

@[expose] public section
noncomputable section
namespace Perm86.P2
open Finset Module Submodule Initial Real
universe u

namespace Ground

def source := Physical.withTrace (Bill.johnsonSource DMix.seed)

theorem rings (K : Type u) [Field K] [CharZero K] : Starting.Rings K :=
  ⟨fun m => ⟨bridge K m,coefficients K m,direction K m⟩, fun _ X j => neighbor X j⟩

end Ground
open Ground

/-- Uniform at each fixed prefix length. The input uses the actual operator
    images and convolution, including for the three-step lower bound. -/
theorem part2_2 (b : ℕ) (hb : 3 ≤ b) :
    ∃ plan : FixedDegreePlan Ground.source b hb, ∃ N ≥ plan.N, ∀ n ≥ N, ∃ hn : plan.N ≤ n,
      let m := plan.fine n hn
      ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n) (n2 : 2 ≤ n)
        (A : LocalInput (bridge K n) L n2) (B : StrictMax A),
        pot A B.Y.Y b sam 0 ≤ m.caps.C*density B.Y.Y/n ∧
          (b=3 → exp (-m.root) ≤ density B.Y.Y) := by
  obtain ⟨p,N,t,q⟩ := Link.eachDegree.{u} Ground.source b hb
  refine ⟨p,max N 16,by omega,fun n hn => ?_⟩
  obtain ⟨h,k⟩ := q n (by omega)
  refine ⟨h,?_⟩
  intro m K _ _ L n2 A B
  have c := columns L n2
  exact k K L (bridge K n) n2 A B (board A _ (spanRoom (by omega))) (laws A) c (slices c)
    (rings K) (coefficients K n) (nested L n2) (Ground.product K n) (grading K n) (odd A)

end Perm86.P2
