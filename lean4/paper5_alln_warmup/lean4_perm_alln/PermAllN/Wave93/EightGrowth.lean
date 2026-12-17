module
public import PermAllN.Wave93.LowShadow
public import PermAllN.Wave93.SmallDefect

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable [Fintype I] [LinearOrder I] {L : I → Parent K n}

theorem missing_edges (P : Parent K n) (hy : n.choose 2 - y P ≤ 8) :
    (levels n 2 \ leaders (Y P)).card ≤ 8 := by
  have h : leaders (Y P) ⊆ levels n 2 :=
    fun _ he => mem_powersetCard.mpr ⟨subset_univ _,leader_size he⟩
  rw [card_sdiff_of_subset h,levels_card,leaders_card]
  exact hy

theorem eight_steps (hn : 1024 ≤ n) (hy : ∀ i, n.choose 2 - y (L i) ≤ 8) :
    width L 2 * (n.choose 4 - 64) ≤ finrank K (M L 4) * n.choose 2 ∧
    ∀ j, 3 ≤ j → 2*j+2 ≤ n → Grows L j := by
  constructor
  · change finrank K (W L 2) * _ ≤ _
    rw [← slice_sum (W L 2),← slice_sum (M L 4),sum_mul,sum_mul]
    apply sum_le_sum
    intro i _
    have he := two_shadow hn (missing_edges _ (hy i)) (fun _ h => leader_size h)
      (fun _ h => leader_size h) (physical_cover L (univ.filter (· < i)) i 2)
    rw [leaders_card,leaders_card] at he
    exact he
  intro j hj he
  by_cases h : j = 3
  · subst j
    change finrank K (W L 3) * n.choose 5 ≤ finrank K (M L 5) * n.choose 3
    rw [← slice_sum (W L 3),← slice_sum (M L 5),sum_mul,sum_mul]
    apply sum_le_sum
    intro i _
    have eq := three_shadow hn (missing_edges _ (hy i)) (fun _ h => leader_size h)
      (fun _ h => leader_size h) (physical_cover L (univ.filter (· < i)) i 3)
    rw [leaders_card,leaders_card] at eq
    exact eq
  exact match_growth L j he fun i => (hy i).trans (by omega)

theorem numeric_three (hn : 1024 ≤ n) : 8 * n^2 ≤ n.choose 3 := by
  have a : 24 * n ≤ (n-1).choose 2 := by
    have b := Nat.choose_mul (n := n-1) (show 1 ≤ 2 by decide)
    change (n-1).choose 2 * 2 = (n-1).choose 1 * (n-1-1).choose 1 at b
    rw [Nat.choose_one_right,Nat.choose_one_right] at b
    have h := Nat.mul_le_mul_left (n-1) (show 50 ≤ n-1-1 by omega)
    omega
  have b := Nat.choose_mul (n := n) (show 1 ≤ 3 by decide)
  change n.choose 3 * 3 = n.choose 1 * (n-1).choose 2 at b
  rw [Nat.choose_one_right] at b
  have c : 24*n^2 ≤ n.choose 3 * 3 := by
    rw [b,show 24*n^2=n*(24*n) by ring]
    exact Nat.mul_le_mul_left _ a
  omega

theorem numeric_four (hn : 1024 ≤ n) : 48 ≤ n.choose 2 ∧ 768 * n.choose 2 ≤ n.choose 4 := by
  have a : 4950 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega : 100 ≤ n)
  have b := Nat.choose_mul (n := n) (show 2 ≤ 4 by decide)
  change n.choose 4 * 6 = n.choose 2 * (n-2).choose 2 at b
  have c : 4950 ≤ (n-2).choose 2 := Nat.choose_le_choose 2 (by omega : 100 ≤ n-2)
  have := Nat.mul_le_mul_left (n.choose 2) c
  omega

theorem four_cost {p q w v : ℕ} (hp : 48 ≤ p) (hq : 768*p ≤ q)
    (hw : p*p+p ≤ w+8) (hv : w*(q-64) ≤ v*p) : 3*((1+p)*q) ≤ 3*v+q := by
  have h₁ : (p*p+p)*q ≤ v*p + 64*(p*p+p) + 8*q := by
    have h₂ : (p*p+p)*(q-64) ≤ v*p + 8*q := by
      calc
        _ ≤ (w+8)*(q-64) := Nat.mul_le_mul_right _ hw
        _ = w*(q-64)+8*(q-64) := add_mul ..
        _ ≤ v*p + 8*q := Nat.add_le_add hv (Nat.mul_le_mul_left 8 (Nat.sub_le _ _))
    have hq' : 64 ≤ q := by omega
    have e : (p*p+p)*q = (p*p+p)*(q-64) + 64*(p*p+p) := by
      rw [mul_comm 64,← mul_add,Nat.sub_add_cancel hq']
    omega
  have h₂ : 384*(p*p+p) ≤ p*q := by
    calc
      _ = p*(384*(p+1)) := by ring
      _ ≤ p*q := Nat.mul_le_mul_left _ (by omega)
  have h₃ := Nat.mul_le_mul_right q hp
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < p)
  rw [show 3*((1+p)*q)*p = 3*((p*p+p)*q) by ring,add_mul (3*v),mul_assoc 3 v,mul_comm q p]
  omega

end PermAllN.Wave93
