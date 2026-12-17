module

public import PermExit1P2.QuadLift
public import PermExit1P2.QuadMass

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {src : P2NumericInterface}
    {e : EndPlan src} {cfg : TreeConfig n}

namespace Quad

open scoped Classical in
def PatternLift (tree : ReadTree A B cfg) (ξ : Flags n) (t : ℕ)
    (v : Cursor K n A.s) (H : Flags n) : Prop :=
  let Y := v.pieces 0
  let V := retain (clean A.J v.R) (v.Rᶜ \ H)
  (∃ Z, joint tree ξ t v Z) ∧
  (∑ k ∈ range (timeEnd n), dim (part H Y k) = dim Y) ∧
  (∀ i, ∑ k ∈ range (timeEnd n), tau (part H Y k) i ≤ tau Y i) ∧
  (∀ i ∈ H, dim (purePresent Y i) ≤ ∑ k ∈ range (timeEnd n),
    if ∃ F ⊆ H, i ∈ F ∧ number F = k then dim (part H Y k) else 0) ∧
  ∀ Z, joint tree ξ t v Z →
    (∑ k ∈ range (timeEnd n), dim (part H Z k) = dim Z) ∧
    ∀ k, map₂ (I.mul 2 A.s) V (part H Y k) ≤ part H Z k

theorem patterns (tree : ReadTree A B cfg) (ξ : Flags n) (t : ℕ)
    (v : Cursor K n A.s) (hv : (tree.flow ξ).reached t v)
    (law : SquareProduct I) (H : Flags n) : PatternLift tree ξ t v H := by
  exact ⟨pairedLeaf hv,mass _ _,tauSum _ _,hasMass _ _,fun Z h =>
    ⟨mass _ _,lift law Z (h.product law) H⟩⟩

end Quad

open Quad

def QuadConclusion (q : QuadScale n e) (tree : ReadTree A B q.sel.tree.config)
    (ξ : Flags n) (t : ℕ) (v : Cursor K n A.s) :=
  ∃ H ⊆ v.Rᶜ, e.quadratic.c₃*H.card ≤ 2*v.R.card ∧ H.card ≤ q.hMax ∧
    let U := v.Rᶜ \ H
    let V := retain (clean A.J v.R) U
    n ≤ U.card+q.T+q.hMax ∧ n ≤ 2*U.card ∧ ranks V U e ∧
      target V U e.quadratic.γ ∧ PatternLift tree ξ t v H

theorem finalQuad40 (q : QuadScale n e) (tree : ReadTree A B q.sel.tree.config)
    (columns : ColumnLaws I L) (nested : Nested L A.J) (law : SquareProduct I)
    (ξ : Flags n) (t : ℕ) (ht : t ≤ q.T) (v : Cursor K n A.s)
    (hv : (tree.flow ξ).reached t v) : QuadConclusion q tree ξ t v := by
  have hw := (fixedFromHeads q.sel.tree.raised columns B.small).2
  have u := (tree.flow ξ).reachedTime (by simp [ReadTree.flow,ReadTree.root]) hv
  have hr : v.R.card ≤ q.T := (Nat.le_add_right _ _).trans (u.2.trans ht)
  obtain ⟨H,hH,c,d,l,b,r⟩ := retainedRanks nested hw q v.R hr n2
  have pos : 0 < (↑(v.Rᶜ \ H).card:ℝ) := by
    exact_mod_cast (show 0 < (v.Rᶜ \ H).card by omega)
  exact ⟨H,hH,c,d,l,b,r,interiorOfRanks r pos,patterns tree ξ t v hv law H⟩

