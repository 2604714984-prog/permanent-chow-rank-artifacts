module
public import PermAllN.Wave93.Shadow
public import PermAllN.Wave93.Arms

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable [CharZero K] {m : ℕ}

omit [CharZero K] in
theorem full_growth [Fintype I] [LinearOrder I] (L : I → Parent K n)
    (hy : ∀ i, n.choose 2 ≤ y (L i)) (j : ℕ) : Grows L j := by
  have h := joint_shadow L j 0 (fun i => Nat.sub_eq_zero_of_le (hy i) |>.le)
  rw [Nat.sub_zero] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show j ≤ j+2 by omega))
  have e := Nat.choose_mul (n := n) (show j ≤ j+2 by omega)
  rw [show j+2-j = 2 by omega] at e
  rw [mul_assoc,e,← mul_assoc,mul_right_comm (width L j),
    mul_right_comm (finrank K (M L (j+2)))]
  exact Nat.mul_le_mul_right _ h

theorem full_y_closure (hn : 2 ≤ n) (T : Table K n m) (h : TrueTable T.w T.L)
    (hy : ∀ i, Live T i → n.choose 2 ≤ y (T.L i)) : 2^(n-1) ≤ m := by
  obtain ⟨s,hs,he⟩ := delete_zero T.w T.L
  have ht : TrueTable (fun i : s => T.w i) (fun i : s => T.L i) := he.trans h
  have hh := from_growth ht (fun i => ((hs i).mp i.property).1) hn
    (fun j _ => full_growth (fun i : s => T.L i) (fun i => hy i ((hs i).mp i.property)) j)
  rw [Fintype.card_coe] at hh
  exact hh.trans (by simpa using card_le_univ s)

theorem polynomial_full_y (hn : 2 ≤ n)
    (c : Fin m → K) (L : Fin m → Fin n → (Fin n × Fin n) → K)
    (h : (∑ a, c a • ∏ i, ∑ e, L a i e • MvPolynomial.X e :
        MvPolynomial (Fin n × Fin n) K) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, MvPolynomial.X (i, σ i))
    (hy : ∀ a, c a ≠ 0 → (∀ i, L a i ≠ 0) → n.choose 2 ≤ y (L a)) :
    2^(n-1) ≤ m := by
  refine full_y_closure hn (⟨c,L⟩ : Table K n m) ?_ (fun i hi => hy i hi.1 hi.2)
  apply Subtype.ext
  simp only [PermExit1.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    term_apply,linear_apply,target_apply]
  exact h

def floorWidth (n h : ℕ) : ℕ → ℕ
  := Nat.twoStepInduction (motive := fun _ => ℕ) 1 (n^2) (fun j u _ =>
    n.choose (j+2)^2 + max u ((u * ((n-j).choose 2 - h)) ⌈/⌉ (j+2).choose j))

theorem floor_add (n h j : ℕ) :
    floorWidth n h (j+2) = n.choose (j+2)^2 + max (floorWidth n h j)
      ((floorWidth n h j * ((n-j).choose 2 - h)) ⌈/⌉ (j+2).choose j) := rfl

theorem growth_floor [Fintype I] [LinearOrder I] {w : I → K} {L : I → Parent K n}
    (ht : TrueTable w L) (hl : ∀ a i, L a i ≠ 0)
    (h : ℕ) (hy : ∀ i, n.choose 2 - y (L i) ≤ h) (k : ℕ) (hk : 2*k ≤ n+2) :
    floorWidth n h k ≤ width L k := by
  induction k using Nat.twoStepInduction with
  | zero => simpa [floorWidth,Nat.twoStepInduction] using width_lower ht 0
  | one => simpa [floorWidth,Nat.twoStepInduction] using width_lower ht 1
  | more j ih _ =>
    have a := ih (by omega)
    have b := (steps ht hl j).1 (by omega)
    have c := joint_shadow L j h hy
    have eq : finrank K (M L (j+2)) + n.choose (j+2)^2 = width L (j+2) := true_width ht _
    rw [floor_add,← eq,add_comm (finrank K _) _]
    apply Nat.add_le_add_left
    refine max_le (by omega) ?_
    apply (ceilDiv_le_iff_le_mul (Nat.choose_pos (show j ≤ j+2 by omega))).mpr
    rw [mul_comm ((j+2).choose j)]
    exact (Nat.mul_le_mul_right _ a).trans c

def fee (n h k : ℕ) :=
  (floorWidth n h k + floorWidth n h (n-k) - n.choose k^2) ⌈/⌉ n.choose k

theorem deficit_bound (T : Table K n m) (ht : TrueTable T.w T.L)
    (h : ℕ) (hy : ∀ i, Live T i → n.choose 2 - y (T.L i) ≤ h)
    (k : ℕ) (hk : k ≤ n) (ha : 2*k ≤ n+2) (hb : n ≤ 2*k+2) : fee n h k ≤ m := by
  obtain ⟨s,hs,he⟩ := delete_zero T.w T.L
  have ht' : TrueTable (fun i : s => T.w i) (fun i : s => T.L i) := he.trans ht
  have lo := growth_floor ht' (fun a => ((hs a).mp a.property).2) h
    (fun a => hy a ((hs a).mp a.property))
  have up := complementary ht' (fun a => ((hs a).mp a.property).1)
    (show k+(n-k)=n by omega)
  have v := (Nat.add_le_add (lo k ha) (lo (n-k) (by omega))).trans up
  have hcard : Fintype.card s ≤ m := by rw [Fintype.card_coe]; simpa using card_le_univ s
  apply (ceilDiv_le_iff_le_mul (Nat.choose_pos hk)).mpr
  rw [mul_comm]
  exact (Nat.sub_le_iff_le_add.mpr v).trans (Nat.mul_le_mul_right _ hcard)


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem deficit_eight_fees : fee 10 7 4 = 489 ∧ fee 11 8 5 = 854 ∧ fee 12 8 5 = 1943 := by
  decide +kernel

end PermAllN.Wave93
