module
public import PermAllN.Wave93B.FiveCuts
public import PermAllN.Wave93B.ExteriorPair

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Sparse
set_option maxHeartbeats 1200000
open MvPolynomial Board
open scoped Pointwise
variable {K I : Type*} [Field K] {j : ℕ}

def TwoCells (L : Parent K n) := ∀ t, (Function.support (L t)).ncard ≤ 2

theorem linear_bound {L : Parent K n} (h : TwoCells L) (i : Fin n) :
    (linear K n (L i)).val.support.card ≤ 2 := by
  classical
  let F := univ.filter (fun g => L i g ≠ 0)
  have hh : F.card ≤ 2 := by
    rw [← Set.ncard_coe_finset,show (F : Set (Cell n)) = Function.support (L i) by ext;simp [F]]
    exact h i
  apply le_trans _ (card_image_le.trans hh : (F.image (fun g => Finsupp.single g 1 : Cell n → Idx n)).card ≤ 2)
  apply card_le_card
  intro d hd
  obtain ⟨g,rfl⟩ : d ∈ Set.range (fun g : Cell n => Finsupp.single g 1) := by
    rw [Finsupp.range_single_one]
    exact Classical.byContradiction fun he =>
      (mem_support_iff.mp hd) ((linear K n (L i)).property.coeff_eq_zero he)
  exact mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,by
    have hh := mem_support_iff.mp hd
    rwa [coeff_linear] at hh⟩,rfl⟩

theorem product_bound {L : Parent K n} (h : TwoCells L) (S : Face n) :
    (subprod L S).val.support.card ≤ 2^S.card := by
  change (∏ i ∈ S, (linear K n (L i)).val).support.card ≤ _
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact (card_le_card (support_mul _ _)).trans
      (Finset.card_add_le.trans (Nat.mul_le_mul (linear_bound h i) ih))

def word (s : Board.Data n) (p : Equiv.Perm s.val.1) : Idx n :=
  ∑ i : s.val.1, Finsupp.single (i.val,(equivOfCardEq s.property (p i)).val) 1

theorem word_rows (s : Board.Data n) (p : Equiv.Perm s.val.1) (i : Fin n) :
    rows (word s p) i = if i ∈ s.val.1 then 1 else 0 := by
  unfold rows word
  simp only [Finsupp.finsetSum_apply]
  rw [sum_comm]
  change (∑ a : s.val.1, rows (Finsupp.single
      (a.val,(equivOfCardEq s.property (p a)).val) 1) i) = _
  simp only [rows_single]
  rw [sum_coe_sort s.val.1 (fun a ↦ if a = i then (1 : ℕ) else 0),sum_ite_eq']

theorem word_cols (s : Board.Data n) (p : Equiv.Perm s.val.1) (i : Fin n) :
    cols (word s p) i = if i ∈ s.val.2 then 1 else 0 := by
  unfold cols word
  simp only [Finsupp.finsetSum_apply]
  rw [sum_comm]
  change (∑ a : s.val.1, cols (Finsupp.single
      (a.val,(equivOfCardEq s.property (p a)).val) 1) i) = _
  simp only [cols_single]
  rw [Equiv.sum_comp p (fun a => if (equivOfCardEq s.property a).val=i then (1:ℕ) else 0),
    Equiv.sum_comp (equivOfCardEq s.property) (fun a ↦ if a.val=i then (1:ℕ) else 0),
    sum_coe_sort s.val.2 (fun a ↦ if a = i then (1 : ℕ) else 0),sum_ite_eq']

theorem word_inj (s : Board.Data n) : Function.Injective (word s) := by
  classical
  intro p q he
  apply Equiv.ext
  intro i
  apply (equivOfCardEq s.property).injective
  apply Subtype.ext
  have e := congrArg (fun d : Idx n => d (i.val,(equivOfCardEq s.property (q i)).val)) he
  simpa [word,Finsupp.finsetSum_apply,Finsupp.single_apply,← Subtype.ext_iff,ite_and] using e

def words (s : Board.Data n) := univ.image (word s)
theorem words_count (s : Board.Data n) : (words s).card = s.val.1.card.factorial := by
  rw [words,card_image_of_injective _ (word_inj s),card_univ,Fintype.card_perm,Fintype.card_coe]

theorem disjoint_words {s t : Board.Data n} (h : s≠t) : Disjoint (words s) (words t) := by
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨p,_,rfl⟩ := mem_image.mp hu
  obtain ⟨q,_,e⟩ := mem_image.mp hv
  apply h
  apply Subtype.ext
  apply Prod.ext
  · ext i
    have hh := congrArg (fun a => rows a i) e
    simp only [word_rows] at hh
    split_ifs at hh <;> grind
  ext i
  have hh := congrArg (fun a => cols a i) e
  simp only [word_cols] at hh
  split_ifs at hh <;> grind

end Sparse

end PermAllN.Wave93B
