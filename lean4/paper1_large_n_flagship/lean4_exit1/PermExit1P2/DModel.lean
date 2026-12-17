module

public import PermExit1P2.DModelExt

@[expose] public section
noncomputable section
namespace Perm86.P2.Transport
open Finset Module Submodule
variable {K F : Type*} [Field K] [Field F] {n d s : ℕ}

/-- Restriction to an actual list of coordinates and their dual span have equal rank. -/
theorem columnRank {ι : Type*} [Fintype ι] (W : Space K n d) (r : ι → Word n d) :
    finrank K (span K (Set.range (fun i => Tall.col W (r i)))) =
      finrank K (W.map (select K r)) := by
  let E := span K (Set.range (fun i => Tall.col W (r i)))
  let f := (select K r).domRestrict W
  have h : E.dualCoannihilator = LinearMap.ker f := by
    ext x
    rw [mem_dualCoannihilator, LinearMap.mem_ker]
    constructor
    · intro a
      funext i
      exact a _ (subset_span ⟨i,rfl⟩)
    intro b
    have g : E ≤ LinearMap.ker (Module.Dual.eval K W x) := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun b i)
    exact fun _ hy => LinearMap.mem_ker.mp (g hy)
  have a := Subspace.finrank_add_finrank_dualCoannihilator_eq E
  rw [h, ← f.finrank_range_add_finrank_ker] at a
  have g := Nat.add_right_cancel a
  unfold f at g
  rwa [LinearMap.range_domRestrict] at g

theorem columnExt (σ : F →+* K) (W : Space F n d) (I : Finset (Word n d)) :
    LinearIndepOn K (Tall.col (ext σ W)) (↑I : Set (Word n d)) ↔
      LinearIndepOn F (Tall.col W) (↑I : Set (Word n d)) := by
  change LinearIndependent K (fun i : I => Tall.col (ext σ W) i.val) ↔
    LinearIndependent F (fun i : I => Tall.col W i.val)
  rw [linearIndependent_iff_card_eq_finrank_span,linearIndependent_iff_card_eq_finrank_span,
    Set.finrank,Set.finrank,columnRank _ (Subtype.val : I → _),columnRank _ (Subtype.val : I → _),
    ← selectExt,dimExt]

/-- A finite set of coordinates sufficient to descend the subspace. -/
def entries (W : Space K n d) : Finset K := by
  classical
  exact univ.image fun p : Fin (finrank K W) × Word n d => (finBasis K W p.1).val p.2

theorem descend (W : Space K n d) (F : Subfield K) (h : ∀ x ∈ entries W, x ∈ F) :
    ∃ U : Space F n d, ext F.subtype U = W := by
  classical
  let b := finBasis K W
  let a : Fin (finrank K W) → Layer F n d := fun j i => ⟨(b j).val i,
    h _ (mem_image.mpr ⟨(j,i),mem_univ _,rfl⟩)⟩
  refine ⟨span F (Set.range a),?_⟩
  rw [extSpan,← Set.range_comp]
  have g := congrArg (Submodule.map W.subtype) b.span_eq
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_subtype_top] at g
  exact g

theorem descendBoth [CharZero K] (W : Space K n d) (V : Space K n s) :
    ∃ (S : Finset K) (σ : Subfield.closure (↑S : Set K) →+* ℂ)
      (A : Space (Subfield.closure (↑S : Set K)) n d)
      (B : Space (Subfield.closure (↑S : Set K)) n s),
      Function.Injective σ ∧ ext (Subfield.closure (↑S : Set K)).subtype A = W ∧
        ext (Subfield.closure (↑S : Set K)).subtype B = V := by
  classical
  let S := entries W ∪ entries V
  let F := Subfield.closure (↑S : Set K)
  obtain ⟨σ,hσ⟩ := embedFinite S
  obtain ⟨A,ha⟩ := descend W F fun x hx =>
    Subfield.subset_closure (show x ∈ S from mem_union_left _ hx)
  obtain ⟨B,hb⟩ := descend V F fun x hx =>
    Subfield.subset_closure (show x ∈ S from mem_union_right _ hx)
  exact ⟨S,σ,A,B,hσ,ha,hb⟩

/-- One coefficient field and one embedding for both inputs, the product,
    every coordinate projection and all independent column sets. -/
theorem toComplex [CharZero K] (W : Space K n d) (V : Space K n s) :
    ∃ (Wc : Space ℂ n d) (Vc : Space ℂ n s), finrank ℂ Vc = finrank K V ∧
      (∀ i, Quad.tau Vc i = Quad.tau V i) ∧
      (∀ I : Finset (Word n d), LinearIndepOn K (Tall.col W) (↑I : Set (Word n d)) →
        LinearIndepOn ℂ (Tall.col Wc) (↑I : Set (Word n d))) ∧
      finrank ℂ (product Wc Vc) = finrank K (product W V) ∧ finrank ℂ Wc = finrank K W := by
  obtain ⟨S,σ,A,B,_,rfl,rfl⟩ := descendBoth W V
  refine ⟨ext σ A,ext σ B,?_,fun i => ?_,fun I => ?_,?_,?_⟩
  · rw [dimExt,dimExt]
  · rw [tauExt,tauExt]
  · rw [columnExt,columnExt]
    exact id
  · rw [← mulExt,← mulExt,dimExt,dimExt]
  · rw [dimExt,dimExt]

end Perm86.P2.Transport
