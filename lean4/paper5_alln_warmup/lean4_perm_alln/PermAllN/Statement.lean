module
public import PermAllN.Generators
public import PermAllN.Ratio
public import PermAllN.Six

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

def degrees (n e : ℕ) := (Finset.range (n+1)).filter fun k => k % 2 = e

theorem total_eq (n e : ℕ) (he : e ≤ 1) :
    total n e (n+1) = ∑ k ∈ degrees n e, n.choose k ^ 2 := by
  unfold total
  rw [← sum_filter_of_ne (p := fun j => e+2*j ≤ n) (by
    intro j _ h
    by_contra hh
    simp [Nat.choose_eq_zero_of_lt (show n < e+2*j by omega)] at h)]
  apply sum_bij (fun j _ => e+2*j)
  · intro j hj
    simp [degrees] at *
    omega
  · intro i _ j _ h
    omega
  · intro k hk
    refine ⟨k/2,?_,?_⟩ <;> simp [degrees] at * <;> omega
  · intros; rfl

theorem peak_eq (n e : ℕ) (he : e ≤ 1) :
    peak n e = (degrees n e).sup n.choose := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    by_cases h : e+2*i ≤ n
    · exact le_sup (f := n.choose) (show e+2*i ∈ degrees n e by simp [degrees]; omega)
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _
  · apply Finset.sup_le
    intro k hk
    have h := (mem_filter.mp hk).2
    simpa only [show e+2*(k/2) = k by omega] using le_peak n e (k/2)

def parityRatio (n e : ℕ) :=
  (∑ k ∈ degrees n e, n.choose k ^ 2) ⌈/⌉ ((degrees n e).sup n.choose)

theorem Dn_formula (n : ℕ) : Dn n = max (parityRatio n 0) (parityRatio n 1) := by
  unfold Dn bound parityRatio
  rw [total_eq n 0 (by decide),total_eq n 1 (by decide),peak_eq n 0 (by decide),
    peak_eq n 1 (by decide)]

/-- A direct statement with no assumptions on the n slots of any parent. -/
theorem polynomial_bound {K : Type*} [Field K] [CharZero K] {n m : ℕ} (hn : 2 ≤ n)
    (c : Fin m → K) (L : Fin m → Fin n → (Fin n × Fin n) → K)
    (h : (∑ a, c a • ∏ i, ∑ e, L a i e • MvPolynomial.X e :
        MvPolynomial (Fin n × Fin n) K) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, MvPolynomial.X (i, σ i)) :
    max (parityRatio n 0) (parityRatio n 1) ≤ m := by
  rw [← Dn_formula]
  apply ChowRank_ge_Dn hn (⟨c,L⟩ : Table K n m)
  apply Subtype.ext
  simp only [PermExit1.eval, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    term_apply,linear_apply,target_apply]
  exact h

theorem ChowRank_ge_ratio {K : Type*} [Field K] [CharZero K] {n m : ℕ} (hn : 2 ≤ n)
    (T : Table K n m) (h : TrueTable T.w T.L) :
    (2^(n-1))^2 ≤ 2*m^2 ∧ 70 * 2^(n-1) ≤ 99*m :=
  ⟨(Dn_square n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ChowRank_ge_Dn hn T h) 2)),
    (Dn_rational n hn).trans (Nat.mul_le_mul_left _ (ChowRank_ge_Dn hn T h))⟩

end PermAllN
