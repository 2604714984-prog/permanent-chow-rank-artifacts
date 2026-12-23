import PCore

/-! Interleaved high and low positions. Count intersections on the cells before
taking triples, so that no matrix computation or external certificate is used. -/
noncomputable section
namespace Paper1.Interleaved
open Finset Module MvPolynomial
abbrev Cells := Finset ℕ
abbrev Family := Finset Cells
def A : Cells := {0,1,2,3,4,5,6,7,10,11}
def B : Cells := insert 8 (A.erase 7)
def C' : Cells := {0,1,8,10,11,20,21,22,23,24}
def D : Cells := {40,41,42,43,44,45,46,47,50,51}
def T (S : Cells) : Family := S.powersetCard 3
def inc (prior : Family) (S : Cells) := (T S \ prior).card

theorem overlap (S U : Cells) : T S ∩ T U = T (S ∩ U) := by
  ext e
  simp only [T,mem_inter,mem_powersetCard,Finset.subset_inter_iff]
  tauto

theorem count (S : Cells) : (T S).card = S.card.choose 3 := card_powersetCard _ _

theorem overlap_counts :
    (T A).card = 120 ∧ (T B).card = 120 ∧ (T C').card = 120 ∧ (T D).card = 120 ∧
    (T A ∩ T B).card = 84 ∧ (T A ∩ T C').card = 4 ∧ (T B ∩ T C').card = 10 ∧
    T A ∩ T C' ⊆ T B ∩ T C' ∧
    T A ∩ T D = ∅ ∧ T B ∩ T D = ∅ ∧ T C' ∩ T D = ∅ := by
  simp only [overlap,count]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,powersetCard_mono ?_,?_,?_,?_⟩
  all_goals decide

def increments : Family → List Cells → List ℕ
  | _, [] => []
  | seen, x::xs => inc seen x :: increments (seen ∪ T x) xs

private theorem no_more (S : Cells) (E : Family) (h : T S ⊆ E) : inc E S = 0 :=
  card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr h)

theorem ordinary : increments ∅ [A,B,C',D,B,D] = [120,36,110,120,0,0] := by
  obtain ⟨ha,hb,hc,hd,hab,_,hbc,sub,had,hbd,hcd⟩ := overlap_counts
  have h₅ : T B ⊆ T A ∪ T B ∪ T C' ∪ T D := by intro x hx; simp [hx]
  have h₆ : T D ⊆ T A ∪ T B ∪ T C' ∪ T D ∪ T B := by intro x hx; simp [hx]
  have e : (T A ∪ T B) ∩ T C' = T B ∩ T C' := by
    rw [union_inter_distrib_right,union_eq_right.mpr sub]
  simp only [increments,empty_union,no_more _ _ h₅,no_more _ _ h₆]
  simp [inc,card_sdiff,e,union_inter_distrib_right,ha,hb,hc,hd,hab,hbc,had,hbd,hcd]

theorem marked : increments ∅ [∅,B,∅,D,B,D] = [0,120,0,120,0,0] := by
  obtain ⟨_,hb,_,hd,_,_,_,_,_,hbd,_⟩ := overlap_counts
  have e : T ∅ = ∅ := by rw [← card_eq_zero,count]; decide
  have h₅ : T B ⊆ T B ∪ T D := subset_union_left
  have h₆ : T D ⊆ T B ∪ T D ∪ T B := by intro x hx; simp [hx]
  simp only [increments,e,union_empty,empty_union,no_more _ _ h₅,no_more _ _ h₆]
  simp [inc,card_sdiff,e,hb,hd,hbd]

theorem high_first : increments ∅ [A,C',D] = [120,116,120] ∧
    (T A ∪ T C' ∪ T D).card = 356 := by
  obtain ⟨ha,_,hc,hd,_,hac,_,_,had,_,hcd⟩ := overlap_counts
  have e : (T A ∪ T C') ∩ T D = ∅ := by rw [union_inter_distrib_right,had,hcd,union_empty]
  constructor
  · simp [increments,inc,card_sdiff,ha,hc,hd,hac,e]
  · have h := card_union_add_card_inter (T A) (T C')
    have k := card_union_add_card_inter (T A ∪ T C') (T D)
    rw [e,card_empty] at k
    omega

theorem order_loss :
    ((increments ∅ [A,B,C',D,B,D]).filter (fun i => decide (120 < 2*i))).sum = 350 ∧
    3*120 - 350 = 10 ∧ 3*120 - (T A ∪ T C' ∪ T D).card = 4 := by
  rw [ordinary,high_first.2]
  decide

theorem marked_cancel {V : Type*} [AddCommGroup V] (a b c d : V) :
    (0:ℤ) • a + (1:ℤ) • b + (0:ℤ) • c + (1:ℤ) • d + (-1:ℤ) • b + (-1:ℤ) • d = 0 := by
  simp

end Paper1.Interleaved
