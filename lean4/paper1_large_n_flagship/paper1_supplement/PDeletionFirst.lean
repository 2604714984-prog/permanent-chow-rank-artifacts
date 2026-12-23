import PDeletion

/-! First derivatives distinguish every sign. For an omitted column j,
assign the other columns bijectively to the free rows. Evaluating their
linear factors gives the orthogonality product of the sign characters. -/

noncomputable section
namespace Paper1
open PermExit1 MvPolynomial Finset PermExit1.F4_Chi.Char

universe u
variable {n : ℕ}

private def reader (K : Type u) [Field K] (t : SigmaN n) (z j : Fin n) :
    Poly K n →ₐ[K] K :=
  aeval fun g => if g.2 = j then 0 else
    (if g.1 = z then 1 else 0) +
      if g.1 = Equiv.swap j z g.2 then rowSign K t g.1 else 0

private theorem read_factor (K : Type u) [Field K] (t : SigmaN n) (z j : Fin n)
    (hz : z.val = 0) (s : SigmaN n) (k : Fin n) :
    reader K t z j (∑ a, rowSign K s a • X (a,k)) =
      if k = j then 0 else
        1 + rowSign K s (Equiv.swap j z k) * rowSign K t (Equiv.swap j z k) := by
  by_cases hk : k = j <;>
    simp [reader,hk,mul_add,sum_add_distrib,sign_first K s z hz]

/-- One evaluation extracts one sign and one omitted column simultaneously. -/
private theorem read_omission (K : Type u) [Field K] (t : SigmaN n) (z j : Fin n)
    (hz : z.val = 0) (s : SigmaN n) (k : Fin n) :
    reader K t z j (columnProduct K s (univ.erase k)) =
      if s = t ∧ k = j then (2 : K)^(n-1) else 0 := by
  rw [columnProduct_eq,map_prod]
  simp_rw [read_factor K t z j hz]
  by_cases hk : k = j
  · subst k
    by_cases he : s = t
    · subst s
      rw [ite_eq_left ⟨rfl,rfl⟩]
      have size : (univ.erase j).card = n-1 := by
        rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      rw [← size,← prod_const]
      apply prod_congr rfl
      intro l hl
      rw [ite_eq_right (mem_erase.mp hl).1,rowSign_sq,one_add_one_eq_two]
    · rw [ite_eq_right (fun e => he e.1)]
      obtain ⟨i,hi⟩ : ∃ i, s.val i ≠ t.val i := by
        by_contra! e
        exact he (Subtype.ext (funext e))
      have iz : i ≠ z := by
        rintro rfl
        exact hi ((s.property i hz).trans (t.property i hz).symm)
      have hj : (Equiv.swap j z).symm i ≠ j := by
        intro e
        apply iz
        rw [← (Equiv.swap j z).apply_symm_apply i,e,Equiv.swap_apply_left]
      apply prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩)
      rw [ite_eq_right hj,Equiv.apply_symm_apply]
      cases hs : s.val i <;> cases ht : t.val i <;> simp [rowSign,hs,ht] at hi ⊢
  · rw [ite_eq_right (fun e => hk e.2)]
    apply prod_eq_zero (mem_erase.mpr ⟨Ne.symm hk,mem_univ _⟩)
    rw [ite_eq_left rfl]

/-- All degree n-1 products, across all signs and missing columns, are independent. -/
theorem omission_independent (K : Type u) [Field K] [CharZero K] (hn : 0 < n) :
    LinearIndependent K (fun p : SigmaN n × Fin n =>
      columnProduct K p.1 (univ.erase p.2)) := by
  classical
  let z : Fin n := ⟨0,hn⟩
  apply Fintype.linearIndependent_iff.mpr
  intro w hw p
  have he := congrArg (reader K p.1 z p.2) hw
  simp only [map_sum,map_smul,read_omission K p.1 z p.2 rfl,map_zero] at he
  rw [sum_eq_single_of_mem p (mem_univ _)] at he
  · simpa using he
  · intro r _ hr
    rw [ite_eq_right (fun e => hr (Prod.ext e.1 e.2)),smul_zero]

private theorem sign_partial (K : Type u) [Field K] (s : SigmaN n) (a j : Fin n) :
    pderiv (a,j) (signTerm s (1 : Fin n → Kˣ) false).val =
      rowSign K s a • columnProduct K s (univ.erase j) := by
  change pderiv (a,j) (subprod (signParent s (1 : Fin n → Kˣ) false) univ).val = _
  rw [subprod_derivative,sum_eq_single_of_mem j (mem_univ _)]
  · simp [signParent,columnProduct]
  · intro k _ hk
    simp [signParent,hk.symm]

/-- Dropping any fixed sign loses every first-row partial of the permanent. -/
theorem first_not_covered (K : Type u) [Field K] [CharZero K] (s : SigmaN n)
    (z j : Fin n) (hz : z.val = 0) :
    pderiv (z,j) (target K n).val ∉
      ⨆ t : {t : SigmaN n // t ≠ s}, D1 (signTerm t.val (1 : Fin n → Kˣ) false).val := by
  classical
  have incl : (⨆ t : {t : SigmaN n // t ≠ s},
      D1 (signTerm t.val (1 : Fin n → Kˣ) false).val) ≤
      LinearMap.ker (reader K s z j).toLinearMap := by
    apply iSup_le
    intro t
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,k⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    change reader K s z j (pderiv (a,k) (signTerm t.val (1 : Fin n → Kˣ) false).val) = 0
    rw [sign_partial,map_smul,read_omission K s z j hz,ite_eq_right (fun e => t.property e.1),
      smul_zero]
  intro h
  have he := LinearMap.mem_ker.mp (incl h)
  change reader K s z j (pderiv (z,j) (target K n).val) = 0 at he
  rw [← glynn_sum K n (by omega)] at he
  simp only [map_sum,Derivation.map_smul,map_smul,sign_partial,
    read_omission K s z j hz,sign_first K _ z hz,one_smul] at he
  rw [sum_eq_single_of_mem s (mem_univ _)] at he
  · have hw : signWeight K s ≠ 0 := div_ne_zero
      (prod_ne_zero_iff.mpr fun i _ => F4_0.sign_ne K s i)
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide)))
    simp [hw] at he
  · intro t _ ht
    simp [ht]

/-- The specific partial ∂₁₃ used in the order-three example, in zero-based cells. -/
theorem first_not_covered_three (K : Type u) [Field K] [CharZero K] (s : SigmaN 3) :
    pderiv (0,2) (target K 3).val ∉
      ⨆ t : {t : SigmaN 3 // t ≠ s}, D1 (signTerm t.val (1 : Fin 3 → Kˣ) false).val :=
  first_not_covered K s 0 2 rfl

end Paper1
