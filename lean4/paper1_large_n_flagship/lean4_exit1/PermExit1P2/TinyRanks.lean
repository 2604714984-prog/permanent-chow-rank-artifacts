module

public import PermExit1P2.TinyEntropy
public import PermExit1P2.LexColumns

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] [CharZero K] {n s j : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n} {A : LocalInput I L n2} {B : StrictMax A}

namespace Tiny

open _root_.Perm86.P2.Lex

theorem dependent (laws : ColumnLaws I L) {S : Flags n} {i : Fin n}
    {x : Layer K n 1} (hx : x ∈ A.X) (u : Avoids x S) (h : L i ∈ slotSpan L S) :
    site x i = 0 := by
  obtain ⟨f,hf⟩ := laws.eval 1 (by omega) x hx ∅ (by simp)
  have e : ∀ j, site x j = f (L j) := fun j => hf j (by simp) (by simp)
  have g : slotSpan L S ≤ LinearMap.ker f := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact LinearMap.mem_ker.mpr ((e j).symm.trans (u j hj))
  exact (e i).trans (LinearMap.mem_ker.mp (g h))

theorem colIndependent {S : Flags n} {i : Fin n} {x : Layer K n 1} {M : Parent K n}
    (r : matchesRank M A.X) (hx : x ∈ A.X) (u : Avoids x S) (y : site x i ≠ 0) :
    M i ∉ slotSpan M S := by
  intro h
  have g : dim (cols A.X (insert i S)) = dim (cols A.X S) := by
    rw [← r,← r,spanInsert,sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr h)]
  have a : cols A.X S ≤ cols A.X (insert i S) :=
    span_mono (Set.image_mono (show (↑S : Set (Fin n)) ⊆ ↑(insert i S) from subset_insert _ _))
  have b := Submodule.eq_of_le_of_finrank_le a (by unfold dim at g;exact_mod_cast g.le)
  let z : A.X := ⟨x,hx⟩
  have d : column A.X i ∈ cols A.X S := by rw [b];exact subset_span ⟨i,mem_insert_self _ _,rfl⟩
  have f : z ∈ (cols A.X S).dualCoannihilator := by
    apply mem_dualCoannihilator _ |>.mpr
    have l : cols A.X S ≤ LinearMap.ker (Module.Dual.eval K A.X z) := by
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact LinearMap.mem_ker.mpr (u _ hj)
    exact fun _ h => LinearMap.mem_ker.mp (l h)
  exact y ((mem_dualCoannihilator z).mp f _ d)

theorem physicalRank (laws : ColumnLaws I L) (sl : P2SliceInterface A) :
    matchesRank L A.X := by
  obtain ⟨M,r⟩ := represent A.X
  intro S
  rw [← r]
  classical
  induction S using Finset.induction_on with
  | empty => simp [slotSpan]
  | @insert i S hi ih =>
    by_cases h : L i ∈ slotSpan L S
    · have k : M i ∈ slotSpan M S := by
        by_contra a
        obtain ⟨x,hx,t,u⟩ := r.direction a
        exact u (dependent (A:=A) laws hx t h)
      rw [spanInsert,spanInsert,sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr h),
        sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr k),ih]
    obtain ⟨x,hx,t,u⟩ := sl.contract S i hi h
    have g := nullityFree M S i (colIndependent r hx t u)
    have d := nullityFree L S i h
    unfold nullity at g d
    linarith

