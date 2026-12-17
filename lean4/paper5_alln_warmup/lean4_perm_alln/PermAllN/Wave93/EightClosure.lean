module
public import PermAllN.Wave93.EightGrowth

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable [Fintype I] [LinearOrder I] [CharZero K] {w : I → K} {L : I → Parent K n}

theorem enough_three (h : TrueTable w L) (hn : 1024 ≤ n)
    (hy : ∀ i, n.choose 2 - y (L i) ≤ 8) : Enough L 3 := by
  have a : n^2 ≤ width L 1 := by simpa using width_lower h 1
  have b : width L 1 * ((n-1).choose 2 - 8) ≤ finrank K (M L 3) * 3 := joint_shadow L 1 8 hy
  have c : finrank K (M L 3) + n.choose 3 ^ 2 = width L 3 := true_width h _
  have d : n.choose 3 * 3 = n.choose 1 * (n-1).choose 2 :=
    Nat.choose_mul (by decide : 1 ≤ 3)
  rw [Nat.choose_one_right] at d
  have hh : n^2 * (n-1).choose 2 ≤ finrank K (M L 3) * 3 + n^2 * 8 := by
    rw [← Nat.sub_le_iff_le_add,← Nat.mul_sub]
    exact (Nat.mul_le_mul_right _ a).trans b
  rw [pow_two n,mul_assoc,← d,← mul_assoc,← pow_two n] at hh
  have := numeric_three hn
  change 3*((n.choose 1+n.choose 3)*n.choose 3) ≤ 3*width L 3 + n.choose 3
  rw [Nat.choose_one_right,add_mul,← pow_two]
  omega

theorem enough_four (h : TrueTable w L) (hn : 1024 ≤ n)
    (hy : ∀ i, n.choose 2 - y (L i) ≤ 8) : Enough L 4 := by
  obtain ⟨i⟩ := some_parent h
  have hm : y (L i) ≤ finrank K (M L 2) := by
    let f : Ambient K I n 2 →ₗ[K] Layer K (Fin n) 2 := LinearMap.proj i
    have hh : Y (L i) ≤ (M L 2).map f := by
      rintro _ ⟨D,rfl⟩
      exact ⟨_,⟨D,rfl⟩,rfl⟩
    exact (Submodule.finrank_mono hh).trans (Submodule.finrank_map_le f _)
  have eq : finrank K (M L 2) + n.choose 2 ^ 2 = width L 2 := true_width h _
  have hw : n.choose 2 * n.choose 2 + n.choose 2 ≤ width L 2 + 8 := by
    rw [← pow_two]; have := hy i; omega
  have v := four_cost (numeric_four hn).1 (numeric_four hn).2 hw (eight_steps hn hy).1
  have e : finrank K (M L 4) + n.choose 4 ^ 2 = width L 4 := true_width h _
  rw [Enough,arm_add,arm_add,arm_zero,Nat.choose_zero_right]
  change 3*((1+n.choose 2+n.choose 4)*n.choose 4) ≤ 3*width L 4 + n.choose 4
  rw [add_mul,← pow_two,mul_add]
  omega

omit [LinearOrder I] in
theorem advance (h : TrueTable w L) (j : ℕ) (hj : 3 ≤ j) (he : 2*j ≤ n+2)
    (h₃ : Enough L 3) (h₄ : Enough L 4)
    (hg : ∀ i, 3 ≤ i → 2*i+2 ≤ n → Grows L i) : Enough L j := by
  induction j using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more j ih _ =>
    by_cases hj' : 3 ≤ j
    · exact enough_step h j (by omega) (hg j hj' (by omega)) (ih hj' (by omega))
    rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
    · exact h₃
    exact h₄

theorem eight_reduced (hn : 1024 ≤ n) (h : TrueTable w L) (hw : ∀ i, w i ≠ 0)
    (hy : ∀ i, n.choose 2 - y (L i) ≤ 8) : 2^(n-1) ≤ Fintype.card I := by
  have a := enough_three h hn hy
  have b := enough_four h hn hy
  have c := (eight_steps hn hy).2
  exact close_arms h hw (by omega) (show n/2 + (n-n/2) = n by omega)
    (advance h _ (by omega) (by omega) a b c) (advance h _ (by omega) (by omega) a b c)

theorem Pencil_HighY_from_1024 {m : ℕ} (hn : 1024 ≤ n) (T : Table K n m)
    (h : TrueTable T.w T.L) (hy : ∀ i, Live T i → n.choose 2 - y (T.L i) ≤ 8) :
    2^(n-1) ≤ m := by
  obtain ⟨ht,hw,_,hm⟩ := reduced T h
  exact (eight_reduced hn ht hw (fun i => hy i ((active_iff T _).mp i.property))).trans hm

theorem polynomial_eight {m : ℕ} (hn : 1024 ≤ n)
    (c : Fin m → K) (L : Fin m → Fin n → (Fin n × Fin n) → K)
    (h : (∑ a, c a • ∏ i, ∑ e, L a i e • MvPolynomial.X e :
        MvPolynomial (Fin n × Fin n) K) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, MvPolynomial.X (i, σ i))
    (hy : ∀ a, c a ≠ 0 → (∀ i, L a i ≠ 0) → n.choose 2 - y (L a) ≤ 8) :
    2^(n-1) ≤ m := by
  refine Pencil_HighY_from_1024 hn (⟨c,L⟩ : Table K n m) ?_ (fun i hi => hy i hi.1 hi.2)
  apply Subtype.ext
  simp only [PermExit1.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    term_apply,linear_apply,target_apply]
  exact h

end PermAllN.Wave93
