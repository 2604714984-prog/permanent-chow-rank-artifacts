import PCore

/-! A four-slot product contributes at most six quadratic generators.
At saturation their joint span equals the target, so it contains a nonzero
product of two linear forms. No independence of the given factors is used. -/
noncomputable section

namespace Paper1
open PermExit1 MvPolynomial Finset Module

universe u v
variable {K : Type u} [Field K] {ι : Type v}

private theorem subprod_first_rank {n : ℕ} (L : Parent K n) (S : Finset (Fin n)) :
    finrank K (D1 (subprod L S).val) ≤ S.card := by
  let words : ↥S → Poly K n := fun t => (subprod L (S.erase t.val)).val
  let U := Submodule.span K (Set.range words)
  have h : D1 (subprod L S).val ≤ U := by
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun g => ?_)
    change pderiv g (subprod L S).val ∈ U
    rw [subprod_derivative]
    refine U.sum_mem fun t ht => U.smul_mem _ ?_
    exact Submodule.subset_span (Set.mem_range_self (f := words) ⟨t, ht⟩)
  let : Module.Finite K U := Module.Finite.span_of_finite K (Set.finite_range words)
  exact (Submodule.finrank_mono h).trans
    ((finrank_range_le_card (R := K) words).trans_eq (Fintype.card_coe S))

def pairWord (L : Parent K 4) (a : PermExit1.Sub (Fin 4) 2) : Poly K 4 :=
  (subprod L a.val).val

def pairSpan (L : Parent K 4) := Submodule.span K (Set.range (pairWord L))

theorem term_second_le (L : Parent K 4) :
    D2 (term L).val ≤ pairSpan L := by
  let W := pairSpan L
  refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun e => ?_)
  change pderiv e.1 (pderiv e.2 (subprod L univ).val) ∈ W
  rw [subprod_derivative, map_sum]
  refine W.sum_mem fun t ht => ?_
  rw [Derivation.map_smul, subprod_derivative]
  refine W.smul_mem _ (W.sum_mem fun s hs => W.smul_mem _ ?_)
  have size : (((univ : Finset (Fin 4)).erase t).erase s).card = 2 := by
    rw [card_erase_of_mem hs, card_erase_of_mem ht, card_univ, Fintype.card_fin]
  exact Submodule.subset_span (Set.mem_range_self (f := pairWord L) ⟨_, size⟩)

theorem pairSpan_bound (L : Parent K 4) : finrank K (pairSpan L) ≤ 6 := by
  refine (finrank_range_le_card (R := K) (pairWord L)).trans ?_
  simp only [PermExit1.Sub, Fintype.card_finset_len, Fintype.card_fin]
  decide

private theorem total_rank_le [Fintype ι] (E : ι → Submodule K (Poly K 4))
    [∀ i, FiniteDimensional K (E i)] :
    finrank K ↥(⨆ i, E i) ≤ ∑ i, finrank K (E i) := by
  classical
  suffices h : ∀ s : Finset ι, finrank K ↥(⨆ i ∈ s, E i) ≤ ∑ i ∈ s, finrank K (E i) by
    have hu : (⨆ i ∈ (univ : Finset ι), E i) = (⨆ i, E i) := by
      exact le_antisymm (iSup₂_le fun i _ => le_iSup E i)
        (iSup_le fun i => le_iSup₂_of_le i (mem_univ _) le_rfl)
    rw [← hu]
    exact h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.iSup_insert, sum_insert hi]
    have e := Submodule.finrank_sup_add_finrank_inf_eq (E i) (⨆ j ∈ s, E j)
    exact (Nat.le_of_add_right_le e.le).trans (Nat.add_le_add_left ih _)

/-- All the inequalities in the six-product dimension count are equalities. -/
theorem saturation_each [Fintype ι] (L : ι → Parent K 4) (h : Cover L)
    (hd : finrank K (D2 (target K 4).val) = 36) (hm : Fintype.card ι ≤ 6) :
    Fintype.card ι = 6 ∧ (⨆ i, D2 (term (L i)).val) = D2 (target K 4).val ∧
      ∀ i, finrank K (D2 (term (L i)).val) = 6 ∧ D2 (term (L i)).val = pairSpan (L i) := by
  let E := fun i => D2 (term (L i)).val
  let : ∀ i, FiniteDimensional K (E i) :=
    fun _ => Module.Finite.span_of_finite K (Set.finite_range _)
  let : ∀ i, FiniteDimensional K (pairSpan (L i)) :=
    fun _ => Module.Finite.span_of_finite K (Set.finite_range _)
  have h₁ : 36 ≤ finrank K ↥(⨆ i, E i) := hd.ge.trans (Submodule.finrank_mono h)
  have h₂ := total_rank_le E
  have each (i : ι) (_ : i ∈ univ) : finrank K (E i) ≤ 6 :=
    (Submodule.finrank_mono (term_second_le (L i))).trans (pairSpan_bound (L i))
  have h₃ := sum_le_sum each
  have endSum : ∑ _i : ι, (6 : ℕ) = Fintype.card ι * 6 := by simp
  have h₄ : ∑ _i : ι, (6 : ℕ) ≤ 36 := by rw [endSum]; omega
  have eq := le_antisymm h₃ (h₄.trans (h₁.trans h₂))
  have full := Submodule.eq_of_le_of_finrank_le h ((h₂.trans (h₃.trans h₄)).trans hd.ge)
  refine ⟨?_, full.symm, fun i => ?_⟩
  · have hc := (h₁.trans h₂).trans (h₃.trans_eq endSum)
    omega
  · have val := (sum_eq_sum_iff_of_le each).mp eq i (mem_univ _)
    exact ⟨val, Submodule.eq_of_le_of_finrank_le (term_second_le (L i))
      ((pairSpan_bound (L i)).trans val.ge)⟩

/-- A cover by at most six products forces a nonzero quadratic of first
derivative rank at most two in the permanent's second derivative space. -/
theorem saturation [CharZero K] [Fintype ι] (L : ι → Parent K 4) (h : Cover L)
    (hd : finrank K (D2 (target K 4).val) = 36) (hm : Fintype.card ι ≤ 6) :
    ∃ p ∈ D2 (target K 4).val, p ≠ 0 ∧ finrank K (D1 p) ≤ 2 := by
  obtain ⟨hc, hs, each⟩ := saturation_each L h hd hm
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨hi, eq⟩ := each i
  obtain ⟨a, ha⟩ : ∃ a, pairWord (L i) a ≠ 0 := by
    by_contra hzero
    have hw : pairSpan (L i) = ⊥ := by
      refine Submodule.span_eq_bot.mpr ?_
      rintro _ ⟨a, rfl⟩
      exact not_ne_iff.mp (fun hne => hzero ⟨a, hne⟩)
    rw [eq, hw] at hi
    simp at hi
  rw [← hs]
  refine ⟨pairWord (L i) a, Submodule.mem_iSup_of_mem i ?_, ha,
    (subprod_first_rank (L i) a.val).trans_eq a.property⟩
  rw [eq]
  exact Submodule.subset_span (Set.mem_range_self a)

end Paper1
