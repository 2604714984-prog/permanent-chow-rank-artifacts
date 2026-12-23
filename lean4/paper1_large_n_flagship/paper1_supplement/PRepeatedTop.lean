import PRepeated

/-! A full matching differentiates the permanent to one and kills every
repeated-cell product. The top ordinary contact rank is therefore zero. -/
noncomputable section
namespace Paper1.Repeated
open PermExit1 PermExit1.F4_0 Finset MvPolynomial
universe u v
variable {n : ℕ} {ι : Type v}
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800

def fullMatch (K : Type u) [Field K] (σ : Equiv.Perm (Fin n)) : Op K n n :=
  term (cells K (atRow σ))

theorem fullMatch_val (K : Type u) [Field K] (σ : Equiv.Perm (Fin n)) :
    (fullMatch K σ).val = ∏ a, X (a, σ a) := product K (atRow σ)

theorem missing_row (K : Type u) [Field K] (r : Pick n) (q : Jobs n) (b : Fin n) :
    pderiv (q.2,b) (term (parents K r q)).val = 0 := by
  change pderiv (q.2,b) (subprod (parents K r q) univ).val = 0
  rw [subprod_derivative]
  apply sum_eq_zero
  intro a _
  have ne : (q.2,b) ≠ edges r q a := by
    by_cases h : a = q.2
    · simp [edges,h,twice,atRow,(r q).property.symm]
    · simp [edges,h,atRow,Ne.symm h]
  rw [parents, cells, ite_eq_right ne, zero_smul]

theorem kills_repeats (K : Type u) [Field K] (σ : Equiv.Perm (Fin n))
    (r : Pick n) (q : Jobs n) :
    act (fullMatch K σ).val (term (parents K r q)).val = 0 := by
  rw [fullMatch_val, ← prod_erase_mul _ _ (mem_univ q.2), act_mul, act_X,
    missing_row, map_zero]

theorem reads_matching (K : Type u) [Field K] (σ τ : Equiv.Perm (Fin n)) :
    act (fullMatch K σ).val (∏ a, X (a,τ a)) = if σ = τ then 1 else 0 := by
  have hm (π : Equiv.Perm (Fin n)) :
      (∏ a, X (a,π a) : Poly K n) = monomial (counts (atRow π)) 1 :=
    (monomial_sum_one _ _).symm
  rw [fullMatch_val, hm, hm, diff_monomial]
  by_cases e : σ = τ
  · subst τ
    have h : ∏ g, (counts (atRow σ) g).descFactorial (counts (atRow σ) g) = 1 := by
      apply prod_eq_one
      rintro ⟨a,b⟩ _
      unfold atRow
      rw [Nat.descFactorial_self, counts_graph]
      split <;> rfl
    rw [ite_eq_left le_rfl, ite_eq_left rfl, tsub_self, h, Nat.cast_one]
    rfl
  · have ne : ¬counts (atRow σ) ≤ counts (atRow τ) := by
      intro he
      apply e
      apply Equiv.ext
      intro a
      have h := he (a,σ a)
      unfold atRow at h
      rw [counts_graph, counts_graph, ite_eq_left rfl] at h
      split at h
      · exact (by assumption : τ a = σ a).symm
      · omega
    rw [ite_eq_right e, ite_eq_right ne]

theorem reads_permanent (K : Type u) [Field K] (σ : Equiv.Perm (Fin n)) :
    act (fullMatch K σ).val (target K n).val = 1 := by
  rw [target_apply, map_sum]
  simp only [reads_matching, sum_ite_eq, mem_univ, ite_true]

/-- This argument works on any family killed by one complete matching. -/
theorem no_contact {K : Type u} [Field K] [CharZero K]
    (L : ι → Parent K n) (hn : 2 ≤ n) (D : Finset ι) (σ : Equiv.Perm (Fin n))
    (killed : ∀ i ∈ D, act (fullMatch K σ).val (term (L i)).val = 0) :
    contactRank L hn D n le_rfl = 0 := by
  have pos : loss L hn D n le_rfl ≠ 0 := by
    intro hz
    have h := (loss_zero L hn D n le_rfl).mp hz
      ((mem_IF L D n le_rfl _).mpr killed)
    have hc := (mem_Ann (target K n) le_rfl _).mp h
    rw [reads_permanent] at hc
    exact one_ne_zero hc
  have bal := (balanceRanks L hn D n le_rfl).2
  rw [Nat.choose_self, one_pow] at bal
  omega

theorem contact_zero (K : Type u) [Field K] [CharZero K] (hn : 2 ≤ n) (r : Pick n) :
    contactRank (parents K r) hn univ n le_rfl = 0 :=
  no_contact _ _ _ (Equiv.refl _) (fun q _ => kills_repeats K _ r q)

theorem ordinary_top (K : Type u) [Field K] [CharZero K] (hn : 2 ≤ n) :
    ∃ L : Jobs n → Parent K n,
      (∀ i, term (L i) ≠ 0) ∧ Nonempty (GridLift L) ∧ T0 L (by omega) ∧
      (∀ σ, (∀ i, act (fullMatch K σ).val (term (L i)).val = 0) ∧
        act (fullMatch K σ).val (target K n).val = 1) ∧
      contactRank L hn univ n le_rfl = 0 := by
  exact ⟨parents K (pick hn), nonzero K _, ⟨grid K _⟩, cover K _ _,
    fun σ => ⟨kills_repeats K σ _, reads_permanent K σ⟩, contact_zero K hn _⟩

end Paper1.Repeated
