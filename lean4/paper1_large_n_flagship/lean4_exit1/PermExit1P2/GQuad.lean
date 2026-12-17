module

public import PermExit1P2.GBase
public import PermExit1.F3Nested
public import PermExit1P2.DModel
public import PermExit1P2.QuadFit

@[expose] public section
noncomputable section
namespace Perm86.P2.Ground
open Finset Module Submodule
universe u
variable {K : Type u} [Field K] {n j s k : ℕ}

theorem lineBound (a b c : ℕ) (ab : a ≤ b)
    (h : a*b ≤ 2*c + a.choose 2) : a*b ≤ 4*c := by
  have t : 2*a.choose 2 ≤ a*b := by
    rw [Nat.choose_two_right]
    have g : a*(a-1) ≤ a*b := Nat.mul_le_mul_left _ (by omega)
    have z : (a-1)*a ≤ a*b := by rwa [Nat.mul_comm (a-1)]
    omega
  omega

theorem edgesRank (V : Space K n 2) (S U : Flags n) :
    Quad.rank V (Quad.meets U S) = (PermExit1.F3.rankEdges V S U : ℝ) := by
  have e : Quad.meets U S = PermExit1.F3.edges S U := by
    ext A
    simp [Quad.meets,Quad.inside,PermExit1.F3.edges,Finset.not_disjoint_iff]
  rw [e]
  let R := PermExit1.F3.edges S U
  have g : Quad.col V '' (↑R : Set (Word n 2)) =
      Set.range (fun i : R => Tall.col V i.val) := by
    ext f
    exact ⟨fun ⟨i,h,h'⟩ => ⟨⟨i,h⟩,h'⟩,fun ⟨i,h'⟩ => ⟨i,i.property,h'⟩⟩
  change (finrank K (span K (Quad.col V '' (↑R : Set (Word n 2)))) : ℝ) = _
  rw [g]
  exact congrArg Nat.cast (Transport.columnRank V (Subtype.val : ↥R → Word n 2))

theorem nested [CharZero K] (L : Parent K n) (n2 : 2 ≤ n) :
    Quad.Nested L ((bridge K n).quad L n2) := by
  intro S U sub
  have m : finrank K (slotSpan L S) ≤ finrank K (slotSpan L U) :=
    Submodule.finrank_mono (span_mono (Set.image_mono sub))
  have r := lineBound _ _ _ m (PermExit1.F3.nestedQuad12 L n2 S U sub)
  rw [edgesRank]
  unfold dim
  exact_mod_cast r

end Perm86.P2.Ground
