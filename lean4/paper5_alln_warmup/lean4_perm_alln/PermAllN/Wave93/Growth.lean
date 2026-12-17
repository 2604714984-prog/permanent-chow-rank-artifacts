module
public import PermAllN.Wave93.MatchShadow
public import PermAllN.Wave93.ThresholdCuts

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable [Fintype I] [LinearOrder I] {L : I → Parent K n}

theorem match_growth (L : I → Parent K n) (j : ℕ) (hj : 2*j+2 ≤ n)
    (hy : ∀ i, n.choose 2 - y (L i) ≤ 2*j) : Grows L j := by
  unfold Grows
  change finrank K (W L j) * _ ≤ _
  rw [← slice_sum (W L j),← slice_sum (M L (j+2)),sum_mul,sum_mul]
  apply sum_le_sum
  intro i _
  let s := univ.filter (· < i)
  have hsub : leaders (Y (L i)) ⊆ levels n 2 :=
    fun _ he => mem_powersetCard.mpr ⟨subset_univ _,leader_size he⟩
  have hh : (levels n 2 \ leaders (Y (L i))).card ≤ 2*j := by
    rw [card_sdiff_of_subset hsub,levels_card,leaders_card]
    exact hy i
  have he := match_shadow hj (fun _ he => leader_size he) (fun _ he => leader_size he)
    (physical_cover L s i j) hh
  rw [leaders_card,leaders_card] at he
  exact he

variable [CharZero K] {w : I → K}

def Enough (L : I → Parent K n) (e : ℕ) :=
  3 * (arm n.choose e * n.choose e) ≤ 3 * width L e + n.choose e

omit [LinearOrder I] in
theorem enough_step (h : TrueTable w L) (j : ℕ) (hj : j ≤ n) (hg : Grows L j)
    (he : Enough L j) : Enough L (j+2) := by
  let p := n.choose j
  let q := n.choose (j+2)
  let t := arm n.choose j
  let v := finrank K (M L (j+2))
  have hp : 0 < p := Nat.choose_pos hj
  have eq : v + q^2 = width L (j+2) := true_width h _
  change width L j * q ≤ v*p at hg
  change 3 * (t*p) ≤ 3 * width L j + p at he
  unfold Enough
  rw [arm_add,← eq]
  change 3 * ((t+q)*q) ≤ 3 * (v+q^2) + q
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = 3*(t*p)*q + 3*q^2*p := by ring
    _ ≤ (3*width L j+p)*q + 3*q^2*p := Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _
    _ = 3*(width L j*q) + p*q + 3*q^2*p := by ring
    _ ≤ 3*(v*p) + p*q + 3*q^2*p := Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hg) _) _
    _ = _ := by ring

omit [LinearOrder I] in
theorem enough_two (h : TrueTable w L) (i : I) (hy : 3*(n.choose 2 - y (L i)) ≤ n.choose 2) :
    Enough L 2 := by
  have hm : y (L i) ≤ finrank K (M L 2) := by
    let f : Ambient K I n 2 →ₗ[K] Layer K (Fin n) 2 := LinearMap.proj i
    have hh : Y (L i) ≤ (M L 2).map f := by
      rintro _ ⟨D,rfl⟩
      exact ⟨_,⟨D,rfl⟩,rfl⟩
    exact (Submodule.finrank_mono hh).trans (Submodule.finrank_map_le f _)
  have eq : finrank K (M L 2) + n.choose 2 ^ 2 = width L 2 := true_width h _
  unfold Enough
  rw [arm_add,arm_zero,show 0+2=2 by rfl,Nat.choose_zero_right,add_mul,one_mul,← pow_two]
  omega

omit [LinearOrder I] in
theorem enough_arm (h : TrueTable w L) (e : ℕ) (he : e ≤ n) (h₂ : Enough L 2)
    (h₃ : e % 2 = 1 → Enough L 3)
    (hg : ∀ j, 2 ≤ j → j+2 ≤ e → j % 2 = e % 2 → Grows L j) : Enough L e := by
  induction e using Nat.twoStepInduction with
  | zero =>
    have a := width_lower h 0
    rw [Enough,arm_zero,← pow_two]
    omega
  | one =>
    have a := width_lower h 1
    rw [Enough,arm_one,← pow_two]
    omega
  | more j ih _ =>
    by_cases hj : 2 ≤ j
    · apply enough_step h j (by omega) (hg j hj le_rfl (by omega))
      exact ih (by omega) (fun _ => h₃ (by omega))
        (fun k hk hke hp => hg k hk (by omega) (by omega))
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact h₂
    exact h₃ rfl

omit [LinearOrder I] in
theorem close_arms (h : TrueTable w L) (hw : ∀ i, w i ≠ 0)
    {k l} (hn : 1 ≤ n) (hk : k+l=n) (a : Enough L k) (b : Enough L l) :
    2^(n-1) ≤ Fintype.card I := by
  have c := complementary h hw hk
  have d : n.choose l = n.choose k := by rw [show l=n-k by omega,Nat.choose_symm (by omega)]
  unfold Enough at a b
  rw [d] at b
  have e := Nat.add_le_add a b
  rw [← mul_add,← add_mul,arm_pair hn hk,add_mul] at e
  rw [pow_two] at c
  by_contra! hh
  have hp := Nat.choose_pos (show k ≤ n by omega)
  have hu := Nat.mul_le_mul_right (n.choose k) hh
  rw [Nat.succ_mul] at hu
  omega

end PermAllN.Wave93
