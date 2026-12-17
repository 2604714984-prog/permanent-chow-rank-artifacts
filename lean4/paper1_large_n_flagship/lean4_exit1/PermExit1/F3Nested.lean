module

public import PermExit1.F3RectangleTest

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Bridge

variable {K : Type*} [Field K] {n : ℕ}
    (L : Parent K n) (n2 : 2 ≤ n) (S T : Finset (Fin n))

def rankEdges (W : Space K n 2) (S T : Finset (Fin n)) :=
  finrank K (W.map (Bridge.select K (Subtype.val : ↥(edges S T) → _)))

theorem fullCost :
    finrank K (range (fullRead L n2 S T)) ≤ rankEdges (J_i L n2) S T + S.card := by
  let : AddCommGroup (J_phys K n n2) := Module.addCommMonoidToAddCommGroup K
  have h := (joinRank (edgeRead L n2 S T) (squareRead L n2 S)).1
  have hle := Submodule.finrank_le (range ((squareRead L n2 S).domRestrict (ker (edgeRead L n2 S T))))
  rw [finrank_pi,Fintype.card_coe] at hle
  unfold fullRead
  refine h.le.trans (Nat.add_le_add ?_ hle)
  rw [rk,edgeRead,range_comp,range_domRestrict,rankEdges,J_i]

theorem colorRank [CharZero K] (hs : S ⊆ T) (R : Finset (Pair n))
    (hr : R ⊆ pairs (leaders (slotSpan L S)) (leaders (slotSpan L T)))
    (hc : ∀ x ∈ R, ∀ y ∈ R, ascending x ↔ ascending y) :
    R.card ≤ finrank K (range (fullRead L n2 S T)) := by
  classical
  let : AddCommGroup (J_phys K n n2) := Module.addCommMonoidToAddCommGroup K
  have hu (a : R) : ∃ u ∈ slotSpan L S, precedes u a.val.1 :=
    (lead_mem _ _).mp (mem_product.mp (mem_filter.mp (hr a.property)).1).1
  have hv (a : R) : ∃ v ∈ slotSpan L T, precedes v a.val.2 :=
    (lead_mem _ _).mp (mem_product.mp (mem_filter.mp (hr a.property)).1).2
  choose u hu hp using hu
  choose v hv hq using hv
  rw [← Fintype.card_coe]
  refine triangular (fun i : R ↦ testQuad K n2 i.val.1 i.val.2) (fullRead L n2 S T)
    (fun i ↦ quadTest n2 (u i) (v i)) (fun i ↦ pairWeight i.val)
    (fun x h i ↦ spanPairZero L n2 S T hs x h _ (hu i) _ (hv i))
    (fun i ↦ mainDiagonal n2 (hp i) (hq i)) ?_
  intro i j h
  by_cases he : pairWeight j.val < pairWeight i.val
  · exact .inr he
  have hw := le_of_not_gt he
  rw [offDiagonal n2 (hp i) (hq i) hw (hc _ i.property _ j.property)] at h
  left
  apply Subtype.ext
  apply uniquePair (hr i.property) (hr j.property)
  by_cases ht : u i j.val.1 * v i j.val.2 = 0
  · rw [ht,zero_add] at h
    exact .inr (pairDetect (hp i) (hq i) _ _ (hw.trans_eq (add_comm _ _)) h)
  · exact .inl (pairDetect (hp i) (hq i) _ _ hw ht)

def localWidth (L : Parent K n) (A : Finset (Fin n)) := finrank K (slotSpan L A)

/-- Split non-axis diagonals into two colors. In either color the leading
    evaluations of actual physical quadrics form a triangular family. -/
theorem nestedQuad12 [CharZero K] (hs : S ⊆ T) :
    localWidth L S * localWidth L T ≤
      2 * (rankEdges (J_i L n2) S T + S.card) + (localWidth L S).choose 2 := by
  classical
  let P := leaders (slotSpan L S)
  let Q := leaders (slotSpan L T)
  let R := pairs P Q
  have h₁ := colorRank L n2 S T hs (R.filter ascending) (filter_subset _ _)
    (fun _ hx _ hy ↦ iff_of_true (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have h₂ := colorRank L n2 S T hs (R.filter fun x ↦ ¬ascending x) (filter_subset _ _)
    (fun _ hx _ hy ↦ iff_of_false (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have h := Nat.add_le_add h₁ h₂
  rw [card_filter_add_card_filter_not,← two_mul] at h
  unfold localWidth
  rw [← leadCard,← leadCard (slotSpan L T)]
  exact (pairBoundCount P Q).trans (Nat.add_le_add_right
    (h.trans (Nat.mul_le_mul_left _ (fullCost L n2 S T))) _)

end PermExit1.F3
