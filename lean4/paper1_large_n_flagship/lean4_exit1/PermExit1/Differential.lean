module

public import PermExit1.SharedCore
public import Mathlib.Data.Nat.Factorial.Basic

/-! The graded differential action and its factorial pairing. -/
@[expose] public section
noncomputable section
open MvPolynomial
namespace PermExit1

variable {K : Type*} [Field K] {n j d k : ℕ}

/-- Degree-additive symbol product. The differential action is a separate map. -/
def mulOp : Op K n j →ₗ[K] Op K n k →ₗ[K] Op K n (j + k) :=
  LinearMap.mk₂ K (fun a b ↦ ⟨a.val * b.val,
      IsHomogeneous.mul (show a.val.IsHomogeneous j from a.property)
        (show b.val.IsHomogeneous k from b.property)⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul ..)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc ..))
    (fun _ _ _ ↦ Subtype.ext (mul_add ..)) (fun _ _ _ ↦ Subtype.ext (mul_smul_comm ..))

@[simp] theorem mulOp_val (a : Op K n j) (b : Op K n k) :
    (mulOp a b).val = a.val * b.val := rfl

/-- Extend a rule on unit monomials to arbitrary polynomials, including zero. -/
def onTerms {M : Type*} [AddCommMonoid M] [Module K M] (f : Idx n → M) :
    Poly K n →ₗ[K] M :=
  (Finsupp.linearCombination K f).comp (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem onTerms_monomial {M : Type*} [AddCommMonoid M] [Module K M]
    (f : Idx n → M) (α : Idx n) (a : K) :
    onTerms f (monomial α a) = a • f α := by
  exact Finsupp.linearCombination_single K a α (v := f)

/-- Constant-coefficient action on the full ring, specified on monomials.
Multiplicativity and the coordinate formula below identify it with iterated partials. -/
def act : Poly K n →ₗ[K] Poly K n →ₗ[K] Poly K n :=
  onTerms fun α ↦ onTerms fun β ↦
    if α ≤ β then monomial (β - α) (↑(∏ g, (β g).descFactorial (α g)) : K) else 0

theorem act_monomial (α β : Idx n) (a b : K) :
    act (monomial α a) (monomial β b) =
      if α ≤ β then monomial (β - α) (a * b * ↑(∏ g, (β g).descFactorial (α g))) else 0 := by
  rw [act, onTerms_monomial, LinearMap.smul_apply, onTerms_monomial]
  split
  · simp only [← map_smul, smul_eq_mul, mul_assoc]
  · simp

theorem diff_monomial (α β : Idx n) :
    act (monomial α (1 : K)) (monomial β 1) =
      if α ≤ β then monomial (β - α) (↑(∏ g, (β g).descFactorial (α g))) else 0 := by
  simp [act_monomial]

@[simp] theorem act_one (p : Poly K n) : act 1 p = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial β b =>
    change act (monomial 0 (1 : K)) _ = _
    rw [act_monomial]
    simp
  | add p q hp hq => rw [map_add, hp, hq]

@[simp] theorem act_X (g : Cell n) (p : Poly K n) : act (X g) p = pderiv g p := by
  induction p using MvPolynomial.induction_on' with
  | monomial β b =>
    rw [X, act_monomial, pderiv_monomial]
    simp only [Finsupp.single_le_iff]
    have h : (∏ t, (β t).descFactorial (Finsupp.single g 1 t)) = β g := by
      rw [Fintype.prod_eq_single g]
      · simp
      · intro t ht
        simp [Finsupp.single_eq_of_ne ht]
    rw [h]
    split
    · simp
    · rename_i hx
      have : β g = 0 := by omega
      simp [this]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

theorem falling_add (α β γ : Idx n) :
    (∏ g, ((γ - β) g).descFactorial (α g)) * (∏ g, (γ g).descFactorial (β g)) =
      ∏ g, (γ g).descFactorial ((α + β) g) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  simpa using (Nat.descFactorial_mul_descFactorial (k := β g) (m := α g + β g)
    (n := γ g) (Nat.le_add_left ..))

theorem act_mul (a b p : Poly K n) : act (a * b) p = act a (act b p) := by
  induction a using MvPolynomial.induction_on' with
  | add a a' ha ha' => simp only [add_mul, map_add, LinearMap.add_apply, ha, ha']
  | monomial α x =>
    induction b using MvPolynomial.induction_on' with
    | add b b' hb hb' => simp only [mul_add, map_add, LinearMap.add_apply, hb, hb']
    | monomial β y =>
      induction p using MvPolynomial.induction_on' with
      | add p p' hp hp' => rw [map_add, map_add, map_add, hp, hp']
      | monomial γ z =>
        rw [monomial_mul_monomial, act_monomial, act_monomial]
        by_cases hb : β ≤ γ
        · rw [ite_eq_left hb, act_monomial]
          simp only [le_tsub_iff_right hb]
          split
          · rw [add_comm α β, tsub_add_eq_tsub_tsub, add_comm β α, ← falling_add, Nat.cast_mul]
            congr 1
            ac_rfl
          · rfl
        · have hab : ¬α + β ≤ γ := fun h ↦ hb (le_trans le_add_self h)
          rw [ite_eq_right hab, ite_eq_right hb, map_zero]

/-- Powers of a coordinate symbol are actual successive derivations. -/
theorem act_X_pow (g : Cell n) (m : ℕ) (p : Poly K n) :
    act (X g ^ m) p = (pderiv (R := K) g)^[m] p := by
  induction m with
  | zero => rw [pow_zero, act_one, Function.iterate_zero_apply]
  | succ m ih => rw [pow_succ', act_mul, act_X, ih, Function.iterate_succ_apply']

theorem diff_comp (h : j + k ≤ d) (a : Op K n j) (b : Op K n k) (p : Hom K n d) :
    act (mulOp a b).val p.val = act a.val (act b.val p.val) ∧
    k ≤ d ∧ j ≤ d - k :=
  ⟨act_mul .., by omega, by omega⟩

theorem euler (p : Hom K n d) : ∑ g, X g * pderiv g p.val = (d : K) • p.val := by
  rw [Nat.cast_smul_eq_nsmul]
  exact IsHomogeneous.sum_X_mul_pderiv p.property

theorem act_expansion (a p : Poly K n) :
    act a p = ∑ α ∈ a.support, ∑ β ∈ p.support,
      act (monomial α (a.coeff α)) (monomial β (p.coeff β)) := by
  conv_lhs => rw [← support_sum_monomial_coeff a, ← support_sum_monomial_coeff p]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

theorem act_over (h : d < j) (a : Op K n j) (p : Hom K n d) : act a.val p.val = 0 := by
  rw [act_expansion]
  refine Finset.sum_eq_zero fun α ha ↦ Finset.sum_eq_zero fun β hb ↦ ?_
  rw [act_monomial, ite_eq_right]
  intro hab
  have ha' : α.degree = j := (IsHomogeneous.degree_eq_sum_deg_support a.property ha).symm
  have hb' : β.degree = d := (IsHomogeneous.degree_eq_sum_deg_support p.property hb).symm
  exact h.not_ge (ha' ▸ hb' ▸ Finsupp.degree_mono hab)

theorem act_homogeneous (_hj : j ≤ d) (a : Op K n j) (p : Hom K n d) :
    (act a.val p.val).IsHomogeneous (d - j) := by
  rw [act_expansion]
  apply IsHomogeneous.sum
  intro α ha
  apply IsHomogeneous.sum
  intro β hb
  rw [act_monomial]
  split
  · rename_i hab
    apply isHomogeneous_monomial
    have ha' : α.degree = j := (IsHomogeneous.degree_eq_sum_deg_support a.property ha).symm
    have hb' : β.degree = d := (IsHomogeneous.degree_eq_sum_deg_support p.property hb).symm
    have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hab)
    rw [map_add, ha', hb'] at h
    omega
  · exact isHomogeneous_zero ..

/-- The codomain carries the residual degree only on the valid side of the guard. -/
def diff (_hj : j ≤ d) : Op K n j →ₗ[K] Hom K n d →ₗ[K] Hom K n (d - j) :=
  LinearMap.mk₂ K (fun a p ↦ ⟨act a.val p.val, act_homogeneous _hj a p⟩)
    (fun a b p ↦ Subtype.ext (congrArg (fun f : Poly K n →ₗ[K] Poly K n ↦ f p.val)
      (map_add act a.val b.val)))
    (fun c a p ↦ Subtype.ext (congrArg (fun f : Poly K n →ₗ[K] Poly K n ↦ f p.val)
      (map_smul act c a.val)))
    (fun a p q ↦ Subtype.ext (map_add (act a.val) p.val q.val))
    (fun c a p ↦ Subtype.ext (map_smul (act a.val) c p.val))

@[simp] theorem diff_val (hj : j ≤ d) (a : Op K n j) (p : Hom K n d) :
    (diff hj a p).val = act a.val p.val := rfl

theorem diff_comp_graded (h : j + k ≤ d) (a : Op K n j) (b : Op K n k) (p : Hom K n d) :
    (diff h (mulOp a b) p).val =
      (diff (show j ≤ d - k by omega) a (diff (show k ≤ d by omega) b p)).val :=
  act_mul ..

theorem act_diag (α : Idx n) (p : Poly K n) :
    constantCoeff (act (monomial α 1) p) = (↑(∏ g, (α g).factorial) : K) * p.coeff α := by
  induction p using MvPolynomial.induction_on' with
  | monomial β b =>
    rw [act_monomial, coeff_monomial]
    by_cases h : β = α
    · subst β
      simp [Nat.descFactorial_self, mul_comm]
    · rw [ite_eq_right h]
      split
      · rename_i hab
        have hsub : β - α ≠ 0 := fun hz ↦ h (le_antisymm (tsub_eq_zero_iff_le.mp hz) hab)
        simp [constantCoeff_monomial, hsub]
      · simp
  | add p q hp hq => simp [hp, hq, mul_add]

theorem act_swap_constant (a p : Poly K n) :
    constantCoeff (act a p) = constantCoeff (act p a) := by
  induction a using MvPolynomial.induction_on' with
  | add a b ha hb => simp [ha, hb]
  | monomial α x =>
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial β y =>
      by_cases h : α = β
      · subst β
        simp [act_monomial, mul_comm]
      · have hz : ∀ (α β : Idx n) (x y : K), α ≠ β →
            constantCoeff (act (monomial α x) (monomial β y)) = 0 := by
          intro α β x y h'
          rw [act_monomial]
          split
          · rename_i hab
            have hsub : β - α ≠ 0 := fun he ↦ h' (le_antisymm hab (tsub_eq_zero_iff_le.mp he))
            simp [constantCoeff_monomial, hsub]
          · simp
        rw [hz _ _ _ _ h, hz _ _ _ _ (Ne.symm h)]

variable [CharZero K]

theorem act_detect (p : Hom K n j) :
    (∀ a : Op K n j, constantCoeff (act a.val p.val) = 0) ↔ p = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    apply MvPolynomial.ext
    intro α
    change p.val.coeff α = (0 : K)
    by_cases ha : α.degree = j
    · have he := h ⟨monomial α 1, isHomogeneous_monomial _ ha⟩
      change constantCoeff (act (monomial α 1) p.val) = 0 at he
      rw [act_diag] at he
      exact (mul_eq_zero.mp he).resolve_left (by
        exact_mod_cast Finset.prod_ne_zero_iff.mpr (fun g _ ↦ Nat.factorial_ne_zero (α g)))
    · exact IsHomogeneous.coeff_eq_zero p.property ha
  · rintro rfl a
    change constantCoeff (act a.val 0) = 0
    simp

/-- The two graded copies pair by the constant coefficient of the action. -/
def actPair : Op K n j →ₗ[K] Module.Dual K (Hom K n j) :=
  LinearMap.mk₂ K (fun a p ↦ constantCoeff (act a.val p.val))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

theorem pair_perfect (K : Type*) [Field K] [CharZero K] (n j : ℕ) :
    ∃ e : Op K n j ≃ₗ[K] Module.Dual K (Hom K n j),
      ∀ a p, e a p = constantCoeff (act a.val p.val) := by
  have hinj : Function.Injective (actPair (K := K) (n := n) (j := j)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    apply (act_detect (show Hom K n j from a)).mp
    intro b
    rw [act_swap_constant]
    exact DFunLike.congr_fun ha (show Hom K n j from b)
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq actPair hinj Subspace.dual_finrank_eq.symm, ?_⟩
  intro a p
  rfl

end PermExit1
