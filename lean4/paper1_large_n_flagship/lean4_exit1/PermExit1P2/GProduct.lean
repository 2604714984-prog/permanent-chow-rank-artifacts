module

public import PermExit1P2.GBase

@[expose] public section
noncomputable section
namespace Perm86.P2.Ground
open Finset Module Submodule
universe u
variable {K : Type u} [Field K] {n j s k : ℕ}

/-- The concrete layer product and the coefficient convolution agree in every field. -/
theorem pairFormula {d : ℕ} (x : Layer K n d) (y : Layer K n s) (C : Word n (s+d)) :
    PermExit1.layerMul y x C = ∑ p ∈ Tall.pairs C d s, x p.1*y p.2 := by
  change PermExit1.sqMul (PermExit1.embedLayer y) (PermExit1.embedLayer x) C.val = _
  rw [PermExit1.sqMul_comm, PermExit1.sqMul_apply,
    ← sum_filter_of_ne (p:=fun T : Flags n => T.card=d)
      (by intro T _ h; by_contra hn; simp [PermExit1.embedLayer_ne x T hn] at h)]
  symm
  have pair (p : Word n d × Word n s) (hp : p ∈ Tall.pairs C d s) :
      p.1.val ⊆ C.val ∧ C.val \ p.1.val = p.2.val := by
    obtain ⟨u,v⟩ := (mem_filter.mp hp).2
    rw [← v]
    refine ⟨subset_union_left,?_⟩
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun ⟨h,g⟩ => h.resolve_left g,fun h => ⟨.inr h,fun hi => disjoint_left.mp u hi h⟩⟩
  apply sum_bij (fun p _ => p.1.val)
  · intro p hp
    exact mem_filter.mpr ⟨mem_powerset.mpr (pair p hp).1,p.1.property⟩
  · intro p hp q hq h
    exact Prod.ext (Subtype.ext h) (Subtype.ext (by rw [← (pair p hp).2,h,(pair q hq).2]))
  · intro T hT
    obtain ⟨sub,r⟩ := mem_filter.mp hT
    have h := mem_powerset.mp sub
    refine ⟨(⟨T,r⟩,⟨C.val \ T,by rw [card_sdiff_of_subset h,C.property,r];omega⟩),
      mem_filter.mpr ⟨mem_univ _,disjoint_sdiff_self_right,?_⟩,rfl⟩
    exact union_sdiff_of_subset h
  · intro p hp
    rw [(pair p hp).2,PermExit1.embedLayer_sub,PermExit1.embedLayer_sub]

theorem product (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    Tall.Product (bridge K n) := fun _ _ x y C => pairFormula x y C

end Perm86.P2.Ground
