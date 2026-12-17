module
public import PermAllN.Wave93B.Low
public import PermAllN.Wave93.SmallDefect

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

theorem low_arithmetic {p q w b : ℕ} (hp : 66 ≤ p) (hq : 7*p ≤ q)
    (hw : p^2 + p ≤ w + 8) (he : 2*q*w ≤ 2*p*b + 2*w) :
    3*((1+p)*q) ≤ 3*b+q := by
  have h₁ : 3*(p^2+p)*q ≤ 3*p*b+3*(p^2+p)+24*q := by
    have := Nat.mul_le_mul_left (q-1) hw
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at this
    rw [mul_add q w] at this
    rw [mul_assoc 2 q, mul_assoc 2 p] at he
    rw [show 3*(p^2+p)*q=3*(q*(p^2+p)) by ring,mul_assoc 3 p]
    omega
  have h₂ : 3*(p^2+p)+24*q ≤ q*p := by
    nlinarith only [hp,hq,Nat.mul_le_mul hq (show 24 ≤ p by omega),
      Nat.mul_le_mul_left p hp, Nat.mul_le_mul_left (p-24) hq,
      show (p-24)*q+24*q=p*q by rw [← add_mul,Nat.sub_add_cancel (by omega)],
      show (p-24)*(7*p)+24*(7*p)=p*(7*p) by rw [← add_mul,Nat.sub_add_cancel (by omega)]]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p by omega)
  nlinarith only [h₁,h₂]

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [LinearOrder I]
    {w : I → K} {L : I → Parent K n}

theorem low_four (h : TrueTable w L) (hn : 12 ≤ n)
    (hy : ∀ i, n.choose 2 - y (L i) ≤ 8) : Enough L 4 := by
  obtain ⟨i⟩ := some_parent h
  have hm : y (L i) ≤ finrank K (M L 2) := by
    let f : Ambient K I n 2 →ₗ[K] Layer K (Fin n) 2 := LinearMap.proj i
    have hh : Y (L i) ≤ (M L 2).map f := by
      rintro _ ⟨D,rfl⟩
      exact ⟨_,⟨D,rfl⟩,rfl⟩
    exact (Submodule.finrank_mono hh).trans (Submodule.finrank_map_le f _)
  have eq : finrank K (M L 2) + n.choose 2 ^ 2 = width L 2 := true_width h _
  have hw : n.choose 2 ^ 2 + n.choose 2 ≤ width L 2 + 8 := by have := hy i;omega
  have hp : 66 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
  have hq : 7 * n.choose 2 ≤ n.choose 4 := by
    have e : n.choose 4 * 6 = n.choose 2 * (n-2).choose 2 := Nat.choose_mul (by decide : 2 ≤ 4)
    have hu : 45 ≤ (n-2).choose 2 := Nat.choose_le_choose 2 (by omega : 10 ≤ n-2)
    have := Nat.mul_le_mul_left (n.choose 2) hu
    omega
  have e := low_arithmetic hp hq hw (low_joint (j := 2) (v := 2) (by omega) hy)
  rw [show 2+2=4 by rfl] at e
  have h₄ : finrank K (M L 4) + n.choose 4 ^ 2 = width L 4 := true_width h _
  rw [Enough,arm_add,arm_add,arm_zero,Nat.choose_zero_right]
  change 3*((1+n.choose 2+n.choose 4)*n.choose 4) ≤ 3*width L 4 + n.choose 4
  rw [add_mul,← pow_two]
  omega

theorem low_three (h : TrueTable w L) (hn : 13 ≤ n)
    (hy : ∀ i, n.choose 2 - y (L i) ≤ 8) : Enough L 3 := by
  have hq : 22*n ≤ n.choose 3 := by
    have e : n.choose 3 * 3 = n.choose 1 * (n-1).choose 2 := Nat.choose_mul (by decide : 1 ≤ 3)
    rw [Nat.choose_one_right] at e
    have hu : 66 ≤ (n-1).choose 2 := Nat.choose_le_choose 2 (by omega : 12 ≤ n-1)
    have := Nat.mul_le_mul_left n hu
    omega
  have hw : n^2 ≤ width L 1 := by simpa using width_lower h 1
  have hg : 2*n.choose 3*width L 1 ≤ 2*n*finrank K (M L 3) + 13*width L 1 := by
    simpa using low_joint (j := 1) (v := 13) (by omega) hy
  have he : 3*(n*n.choose 3) ≤ 3*finrank K (M L 3)+n.choose 3 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    have h₁ := Nat.mul_le_mul_left (2*n.choose 3-13) hw
    rw [Nat.sub_mul,Nat.sub_mul] at h₁
    have h₂ : 2*n.choose 3*n^2 ≤ 2*n*finrank K (M L 3)+13*n^2 := by omega
    nlinarith only [h₂,Nat.mul_le_mul_left n hq,Nat.zero_le (n^2)]
  have ec : finrank K (M L 3) + n.choose 3 ^ 2 = width L 3 := true_width h _
  change 3*((n.choose 1+n.choose 3)*n.choose 3) ≤ 3*width L 3+n.choose 3
  rw [Nat.choose_one_right,add_mul,← pow_two]
  omega

theorem twelve_reduced (hn : 12 ≤ n) (h : TrueTable w L) (hw : ∀ i, w i ≠ 0)
    (hy : ∀ i, n.choose 2-y (L i) ≤ 8) : 2^(n-1) ≤ Fintype.card I := by
  have e (k : ℕ) (hk : 3 ≤ k) (ha : 2*k ≤ n+2) (hp : k%2=1 → 13 ≤ n) : Enough L k := by
    induction k using Nat.twoStepInduction with
    | zero => omega
    | one => omega
    | more j ih _ =>
      by_cases hj : 3 ≤ j
      · apply enough_step h j (by omega) _ (ih hj (by omega) (by omega))
        rcases hj.eq_or_lt with rfl|he
        · exact grows_three (by omega) hy
        exact match_growth L j (by omega) fun i => (hy i).trans (by omega)
      rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
      · exact low_three h (by omega) hy
      exact low_four h hn hy
  exact close_arms h hw (by omega) (show n/2+(n-n/2)=n by omega)
    (e _ (by omega) (by omega) (by omega)) (e _ (by omega) (by omega) (by omega))

omit [Fintype I] [LinearOrder I] in
theorem Pencil_HighY_from_12 {m : ℕ} (hn : 12 ≤ n) (T : Table K n m)
    (h : TrueTable T.w T.L) (hy : ∀ i, Live T i → n.choose 2-y (T.L i) ≤ 8) :
    2^(n-1) ≤ m := by
  obtain ⟨ht,hw,_,hm⟩ := reduced T h
  exact (twelve_reduced hn ht hw (fun i => hy i ((active_iff T _).mp i.property))).trans hm

end PermAllN.Wave93B

