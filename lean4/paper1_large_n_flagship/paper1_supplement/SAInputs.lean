import PermExit1.F3Joint
import PermExit1.F3Shadow
import PermExit1.F4Shadow

/-! Direct statements for the quantifiers of Lemmas 1 and 3. -/
noncomputable section
namespace Paper1
open PermExit1 Module LinearMap MvPolynomial Finset

universe u
variable {K : Type u} [Field K] {n j b : ℕ}

/-- A presentation in b arbitrary linear forms bounds the first rank by b.
No independence of the forms or homogeneity of the presenting expression is required. -/
theorem first_rank_of_expression (p : Hom K n j) (L : Fin b → Hom K n 1)
    (F : MvPolynomial (Fin b) K) (h : p.val = aeval (fun i => (L i).val) F) :
    finrank K (LinearMap.range (Board.first p)) ≤ b := by
  let E : Op K n 1 →ₗ[K] (Fin b → K) := LinearMap.pi fun i =>
    ((lcoeff K 0).comp (act.flip (L i).val)).domRestrict _
  have hk : ker E ≤ ker (Board.first p) := by
    intro a ha
    have hd (i : Fin b) : act a.val (L i).val = 0 := by
      have hz : constantCoeff (act a.val (L i).val) = 0 := congrFun (mem_ker.mp ha) i
      have hm : act a.val (L i).val ∈ homogeneousSubmodule (Cell n) K 0 :=
        act_homogeneous le_rfl a (L i)
      rw [homogeneousSubmodule_zero,Submodule.mem_one] at hm
      obtain ⟨c,hc⟩ := hm
      change C c = _ at hc
      rw [← hc,constantCoeff_C] at hz
      rw [← hc,hz,map_zero]
    change act a.val p.val = 0
    rw [h]
    clear h
    induction F using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      exact act_over (by decide : 0 < 1) a ⟨C c, isHomogeneous_C _ c⟩
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | mul_X x i hx =>
      rw [map_mul, MvPolynomial.aeval_X, F3.firstRule, hx, hd, zero_mul, mul_zero, add_zero]
  have hl := Submodule.finrank_mono hk
  have hm := E.finrank_range_add_finrank_ker
  have hn := (Board.first p).finrank_range_add_finrank_ker
  have ht := Submodule.finrank_le (LinearMap.range E)
  rw [finrank_pi, Fintype.card_fin] at ht
  omega

/-- The variable-count corollary for the actual joint kernel. -/
theorem board_variable_count [CharZero K] (n2 : 2 ≤ n) (hj : j ≤ n)
    (p : Hom K n j) (hp : p ≠ 0) (hq : ∀ Q ∈ J_phys K n n2, act Q.val p.val = 0)
    (L : Fin b → Hom K n 1) (F : MvPolynomial (Fin b) K)
    (h : p.val = aeval (fun i => (L i).val) F) : j^2 ≤ b :=
  (board_rank n2 hj p hp hq).trans (first_rank_of_expression p L F h)

open PermExit1.F4_0

/-- Cleared denominators in the strict shadow estimate. The two spaces can be
arbitrary, and the inclusion uses all pairs. This also includes j=0, n=2. -/
theorem strict_two_step_shadow (hj : j+2 ≤ n)
    (V : Submodule K (Layer K (Fin n) j))
    (W : Submodule K (Layer K (Fin n) (j+2)))
    (hm : ∀ x ∈ V, ∀ y : Layer K (Fin n) 2, layerMul x y ∈ W) :
    let v := finrank K V
    let b' := finrank K W
    n.choose (j+2) * v ≤ n.choose j * b' ∧
    (n.choose (j+2) * v = n.choose j * b' ↔
      (v = 0 ∧ b' = 0) ∨ (v = n.choose j ∧ b' = n.choose (j+2))) := by
  intro v b'
  have hs : (F3.shadow₂ (pivots V)).card ≤ b' :=
    (card_le_card (pivot_shadow V W hm)).trans_eq (pivot_count W)
  obtain ⟨hle,heq⟩ := F3.doubleShadow hj (pivots V)
  rw [pivot_count] at hle heq
  change v * _ ≤ _ at hle
  have ht := Nat.mul_le_mul_right ((j+2).choose 2) hs
  have hbin : n.choose (j+2) * (j+2).choose 2 = n.choose j * (n-j).choose 2 := by
    have he := Nat.choose_mul (n := n) (show j ≤ j+2 by omega)
    rw [← Nat.choose_symm (show j ≤ j+2 by omega)] at he
    simpa using he
  have hj0 := Nat.choose_pos (show j ≤ n by omega)
  constructor
  · apply le_of_mul_le_mul_right _ (Nat.choose_pos (show 2 ≤ j+2 by omega))
    rw [mul_right_comm,hbin,mul_assoc,mul_comm _ v,mul_assoc]
    exact Nat.mul_le_mul_left _ (hle.trans ht)
  constructor
  · intro h
    have he : v * (n-j).choose 2 = b' * (j+2).choose 2 := by
      apply Nat.eq_of_mul_eq_mul_left hj0
      rw [← mul_assoc,mul_right_comm,← hbin,mul_right_comm,h,mul_assoc]
    rcases heq (le_antisymm hle (ht.trans_eq he.symm)) with hem|hall
    · have hv : v = 0 := by rw [show v = _ from (pivot_count V).symm, hem, card_empty]
      rw [hv,mul_zero] at h
      exact Or.inl ⟨hv,(mul_eq_zero.mp h.symm).resolve_left hj0.ne'⟩
    · have hv : v = n.choose j := by
        rw [show v = _ from (pivot_count V).symm,hall]
        simp [PermExit1.Sub]
      rw [hv,mul_comm (n.choose (j+2))] at h
      exact Or.inr ⟨hv,(Nat.eq_of_mul_eq_mul_left hj0 h).symm⟩
  · rintro (⟨hv,hb⟩|⟨hv,hb⟩) <;> rw [hv,hb] <;> ring

end Paper1
