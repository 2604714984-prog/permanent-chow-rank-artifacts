module

public import PermExit1P2.PatternWeight

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex
open Starting Quad

set_option maxHeartbeats 500000 in
theorem pureRead (e : Labels R m) {V : Space K n s} (p : P ⊆ R) (hs : P.card+d=s)
    (h : Supported R P V) (i : Fin m) :
    dim (purePresent (V.map (e.read K p hs)) i) = dim (purePresent V (e.f i)) := by
  have y : Supported R P (absentImage V (e.f i)) := by
    rintro _ ⟨x,hx,rfl⟩ A hz
    exact h x hx A (fun z => hz (by simp [away,wordProject,z]))
  have eq (x : Layer K n s) :
      away K d i (e.read K p hs x) = e.read K p hs (away K s (e.f i) x) := by
    simp [away,e.markRead]
  have a : absentImage (V.map (e.read K p hs)) i =
      (absentImage V (e.f i)).map (e.read K p hs) := by
    apply le_antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,(eq x).symm⟩
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,eq x⟩
  have t : dim (absentImage (V.map (e.read K p hs)) i)+dim (purePresent (V.map (e.read K p hs)) i) =
      dim (V.map (e.read K p hs)) := rankOfMap (away K d i) (V.map (e.read K p hs))
  rw [a,e.dimRead p hs y,e.dimRead p hs h] at t
  exact add_left_cancel (t.trans (rankOfMap (away K s (e.f i)) V).symm)

theorem centered (V : Space K m s) (i : Fin m) (lo : 0 < s) (hi : s < m) :
    let θ := (s:ℝ)/m
    dim (purePresent V i)/m.choose s-θ*density V = θ*(1-θ)*(nodeP V i-nodeV V i) := by
  intro θ
  have a := splitWeight m s lo hi (dim (purePresent V i)) (dim (absentImage V i))
  have b := splitWeight m s lo hi (dim (purePresent V i)) 0
  simp only [mixMean,zero_div,mul_zero,add_zero] at a b
  rw [add_comm (dim (purePresent V i)),show dim (absentImage V i)+dim (purePresent V i) = dim V from
    rankOfMap (away K s i) V] at a
  unfold density nodeP nodeV θ
  rw [← b,← a]
  ring
