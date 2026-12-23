import PProducts
import PBoard
import PermExit1.F4Exclude
import PermExit1.F4Compare

/-! Four real slots. The products and the quadrics use the same physical
cells as the permanent; only the slot labels are square-zero. -/
noncomputable section
namespace Paper1.SlotExamples
open PermExit1 PermExit1.F4_0 MvPolynomial Module Finset

universe u
variable {K : Type u} [Field K]

abbrev Pair := PermExit1.Sub (Fin 4) 2
abbrev Two (K : Type u) := Layer K (Fin 4) 2

theorem pair_cases (S : Pair) :
    S.val = {0,1} ∨ S.val = {0,2} ∨ S.val = {0,3} ∨
    S.val = {1,2} ∨ S.val = {1,3} ∨ S.val = {2,3} := by
  obtain ⟨a,b,ne,e⟩ := card_eq_two.mp S.property
  rw [e]
  fin_cases a <;> fin_cases b <;> first | exact False.elim (ne rfl) | decide

theorem pair_read (P : Parent K 4) (q : Op K 4 2) (S : Pair) {a b : Fin 4}
    (ne : a ≠ b) (e : S.val = {a,b}) :
    phi P 2 (by decide) q S = pairVal (P a) (P b) q := by
  change slotMap P q.val S.val = _
  rw [e, pairVal_eq P q ne]

theorem second_rank [CharZero K] (P : Parent K 4) (h : LinearIndependent K P) :
    finrank K (D2 (term P).val) = 6 := by
  rw [second_eq]
  exact (F4_W.W.slice_rank P (show 2 ≤ 4 by decide)).trans (full_rank h 2 (by decide))

/-- Failure mode A. The six labelled pairs collapse to at most four words. -/
theorem repeated_bound (P : Parent K 4) (h : P 0 = P 1) :
    finrank K (D2 (term P).val) ≤ 4 := by
  let l := fun t => (linear K 4 (P t)).val
  let w : Fin 4 → Poly K 4 := ![l 0*l 0, l 0*l 2, l 0*l 3, l 2*l 3]
  let W := Submodule.span K (Set.range w)
  have inc : pairSpan P ≤ W := by
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun S => ?_)
    change (∏ t ∈ S.val, l t) ∈ W
    have eq : l 1 = l 0 := by simp [l,h]
    rcases pair_cases S with e|e|e|e|e|e <;> rw [e, prod_pair (by decide)] <;>
      (try rw [eq]) <;> apply Submodule.subset_span
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  let : FiniteDimensional K W := Module.Finite.span_of_finite K (Set.finite_range w)
  exact (Submodule.finrank_mono ((term_second_le P).trans inc)).trans
    ((finrank_range_le_card (R := K) w).trans_eq (Fintype.card_fin 4))

section Signs
variable (s : SigmaN 4) (d : Fin 4 → Kˣ)

theorem sign_cell (a b : Fin 4) :
    slotMap (signParent s d false) (X (a,b)) =
      ((d a : K) * rowSign K s a) • unit K {b} := by
  funext S
  by_cases h : S.card = 1
  · obtain ⟨t,rfl⟩ := card_eq_one.mp h
    simp [slotMap_X,signParent,unit,eq_comm]
  · change slotMap _ (cellOp K (a,b)).val S = _
    rw [slotMap_support _ (cellOp K (a,b)) S h]
    simp [unit,show S ≠ {b} from fun he => h (by simp [he])]

theorem sign_rectangle (a a' b b' : Fin 4) :
    phi (signParent s d false) 2 (by decide)
      (cellPair K (a,b) (a',b') - cellPair K (a,b') (a',b)) = 0 := by
  apply embedLayer_injective
  rw [embed_phi, map_zero]
  change slotMap _ (X (a,b) * X (a',b') - X (a,b') * X (a',b)) = 0
  simp only [map_sub, slotMap_mul, sign_cell, map_smul, LinearMap.smul_apply,
    smul_smul, sqMul_comm (unit K {b'}) (unit K {b}), sub_self]

theorem sign_same_row (a b c : Fin 4) (ne : b ≠ c) :
    slotMap (signParent s d false) (X (a,b) * X (a,c)) =
      ((d a : K)^2) • unit K {b,c} := by
  rw [slotMap_mul, sign_cell, sign_cell, map_smul, map_smul, LinearMap.smul_apply,
    smul_smul, mul_mul_mul_comm, rowSign_sq, mul_one, ← sq, sqMul_basis]
  simp [mulBasis, ne]

/-- The physical same-row operators supply a basis, even though all
rectangle differences vanish. -/
theorem sign_full [CharZero K] :
    FullAt (signParent s d false) (by decide) ∧
    finrank K (D2 (signTerm s d false).val) = 6 ∧
    finrank K (J_i (signParent s d false) (by decide)) = 6 := by
  let P := signParent s d false
  have li : LinearIndependent K P := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw b
    have e := congrFun hw (0,b)
    simp [Finset.sum_apply,P,signParent,sign_ne] at e
    exact e
  have full : J_i P (by decide) = ⊤ := by
    apply top_unique
    intro x _
    have hm (S : Pair) : Pi.basisFun K _ S ∈ J_i P (by decide) := by
      rw [Pi.basisFun_apply]
      obtain ⟨b,c,ne,e⟩ := card_eq_two.mp S.property
      apply ((J_i P (by decide)).smul_mem_iff (pow_ne_zero 2 (d 0).ne_zero)).mp
      refine ⟨cellPair K (0,b) (0,c), (mem_Ann _ _ _).mpr (axis_ann _ _ (.inl rfl)),
        embedLayer_injective ?_⟩
      rw [embed_phi, map_smul, embed_single, e]
      exact sign_same_row s d 0 b c ne
    rw [← (Pi.basisFun K Pair).sum_repr x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hm i)
  exact ⟨⟨li, full⟩, second_rank P li, by
    change finrank K (J_i P (by decide)) = _
    rw [full,finrank_top,layer_finrank]
    decide⟩
end Signs

section AllRepeated
variable (l : Cell 4 → K)

def fourSame (l : Cell 4 → K) : Parent K 4 := fun _ => l
def allTwo (K : Type u) [Field K] : Two K := fun _ => 2

theorem repeated_read (f : Op K 4 1)
    (hf : ∀ i : Fin 4, slotMap (fourSame l) f.val {i} = 1) :
    phi (fourSame l) 2 (by decide) (mulOp f f) = allTwo K := by
  funext S
  change slotMap (fourSame l) (f.val * f.val) S.val = 2
  rw [slotMap_mul,sqMul_singleton _ _ (slotMap_support (fourSame l) f)]
  obtain ⟨a,b,ne,e⟩ := card_eq_two.mp S.property
  rw [e]
  simp [ne, erase_insert_of_ne ne, hf, one_add_one_eq_two]

theorem repeated_top (K : Type u) [Field K] :
    top (n := 4) (j := 2) (by decide) (allTwo K) (allTwo K) = 24 := by
  rw [top_apply]
  norm_num [allTwo,PermExit1.Sub,Fintype.card_finset_len,Nat.choose]

theorem repeated_line [CharZero K] (hl : l ≠ 0) :
    Phi (fourSame l) 2 (by decide) = Submodule.span K {allTwo K} := by
  apply le_antisymm
  · rintro _ ⟨q,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨pairVal l l q / 2, ?_⟩
    funext S
    obtain ⟨a,b,ne,e⟩ := card_eq_two.mp S.property
    rw [pair_read _ _ S ne e]
    change (pairVal l l q / 2) * 2 = pairVal l l q
    exact div_mul_cancel₀ _ (by norm_num)
  · apply Submodule.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    obtain ⟨g,hg⟩ := Function.ne_iff.mp hl
    change l g ≠ 0 at hg
    let f : Op K 4 1 := (l g)⁻¹ • cellOp K g
    have hf (i : Fin 4) : slotMap (fourSame l) f.val {i} = 1 := by
      change slotMap (fourSame l) ((l g)⁻¹ • X g) {i} = 1
      rw [map_smul,Pi.smul_apply,slotMap_X]
      exact inv_mul_cancel₀ hg
    exact ⟨mulOp f f, repeated_read l f hf⟩

/-- In the all-repeated example the line has a nonzero top pairing, the
two radicals have dimensions zero and five, and each quotient is a line. -/
theorem repeated_radicals [CharZero K] (hl : l ≠ 0) :
    finrank K (Two K) = 6 ∧
    finrank K (Phi (fourSame l) 2 (by decide)) = 1 ∧
    finrank K (inner (fourSame l) 2 (by decide)) = 0 ∧
    finrank K (outer (fourSame l) 2 (by decide)) = 5 ∧
    finrank K (Qi (fourSame l) 2 (by decide)) = 1 ∧
    finrank K (Qo (fourSame l) 2 (by decide)) = 1 := by
  let P := fourSame l
  have e : Phi P 2 (by decide) = Submodule.span K {allTwo K} := repeated_line l hl
  have line : finrank K (Phi P 2 (by decide)) = 1 := by
    rw [e]
    apply finrank_span_singleton
    intro hz
    have h := repeated_top K
    rw [hz] at h
    norm_num at h
  have inz : inner P 2 (by decide) = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    have u : allTwo K ∈ Phi P 2 (by decide) := by
      rw [e]
      exact Submodule.subset_span (Set.mem_singleton _)
    have h₀ := (mem_outer P 2 (by decide) v).mp hv.2 ⟨allTwo K, u⟩
    have h₁ : v ∈ Phi P 2 (by decide) := hv.1
    rw [e] at h₁
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h₁
    change top (n := 4) (j := 2) (by decide) (a • allTwo K) (allTwo K) = 0 at h₀
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,repeated_top] at h₀
    rw [(mul_eq_zero.mp h₀).resolve_right (by norm_num),zero_smul]
    exact Submodule.zero_mem _
  have inn : finrank K (inner P 2 (by decide)) = 0 := by rw [inz,finrank_bot]
  have out := outer_rank P 2 (by decide)
  change finrank K (Phi P 2 (by decide)) + finrank K (outer P 2 (by decide)) = 6 at out
  rw [line] at out
  have q := Htrue_add_inner P 2 (by decide)
  rw [inn,add_zero,line] at q
  have out' : finrank K (outer P 2 (by decide)) = 5 := by omega
  exact ⟨layer_finrank K 4 2, line, inn, out', q,
    (roots_quot P 2 (by decide)).finrank_eq.symm.trans q⟩
end AllRepeated

end Paper1.SlotExamples
