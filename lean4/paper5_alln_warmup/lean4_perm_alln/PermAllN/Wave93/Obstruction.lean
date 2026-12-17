module
public import PermAllN.Wave93.EightClosure

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}
 
theorem first_numeric (hn : 52 ≤ n) : 8 * n^2 ≤ n.choose 3 := by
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


variable [Fintype I] [LinearOrder I] [CharZero K] {L : I → Parent K n} {w : I → K}

theorem first_52 (h : TrueTable w L) (hn : 52 ≤ n)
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
  have := first_numeric hn
  change 3*((n.choose 1+n.choose 3)*n.choose 3) ≤ 3*width L 3 + n.choose 3
  rw [Nat.choose_one_right,add_mul,← pow_two]
  omega


def weakSlice (L : I → Parent K n) (j : ℕ) (i : I) :=
  let s := univ.filter (· < i)
  finrank K (slice (M L (j+2)) s i) * n.choose j <
    finrank K (slice (W L j) s i) * n.choose (j+2)

omit [CharZero K] in
theorem weak_witness {j : ℕ} (hj : 2*j+2 ≤ n) (hg : ¬ Grows L j) :
    ∃ i, weakSlice L j i ∧ 2*j < n.choose 2 - y (L i) := by
  by_contra! he
  apply hg
  unfold Grows
  change finrank K (W L j) * _ ≤ _
  rw [← slice_sum (W L j),← slice_sum (M L (j+2)),sum_mul,sum_mul]
  apply sum_le_sum
  intro i _
  by_contra! h
  have hx := he i h
  have hd : (levels n 2 \ leaders (Y (L i))).card ≤ 2*j := by
    have hsub : leaders (Y (L i)) ⊆ levels n 2 :=
      fun _ ha => mem_powersetCard.mpr ⟨subset_univ _,leader_size ha⟩
    rw [card_sdiff_of_subset hsub,levels_card,leaders_card]
    exact hx
  have hm := match_shadow hj (fun _ h => leader_size h) (fun _ h => leader_size h)
    (physical_cover L (univ.filter (· < i)) i j) hd
  rw [leaders_card,leaders_card] at hm
  exact h.not_ge hm

theorem short_witness (hn : 13 ≤ n) (h : TrueTable w L) (hw : ∀ i, w i ≠ 0)
    (hy : ∀ i, n.choose 2 - y (L i) ≤ 8) (hm : Fintype.card I < 2^(n-1)) :
    n < 1024 ∧ ∃ j, 1 ≤ j ∧ j ≤ 3 ∧ (j%2=1 → n%2=1) ∧
      (j=1 → n < 52 ∧ ¬ Enough L 3) ∧
      ∃ i, weakSlice L j i ∧ 2*j < n.choose 2 - y (L i) := by
  refine ⟨lt_of_not_ge (fun he => hm.not_ge (eight_reduced he h hw hy)),?_⟩
  obtain ⟨i⟩ := some_parent h
  have h₂ : Enough L 2 := by
    apply enough_two h i
    have hu : 78 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega : 13 ≤ n)
    have := hy i; omega
  by_cases he : n%2 = 1 ∧ ¬ Enough L 3
  · have ht : n < 52 := lt_of_not_ge fun hh => he.2 (first_52 h hh hy)
    have hg : ¬ Grows L 1 := fun a => he.2 (enough_first h (by omega) a)
    exact ⟨1,by decide,by decide,fun _ => he.1,fun _ => ⟨ht,he.2⟩,
      weak_witness (by omega) hg⟩
  have h₃ : n%2=1 → Enough L 3 := fun e => by_contra fun he' => he ⟨e,he'⟩
  have hh : ¬ ∀ j, 2 ≤ j → 2*j+2 ≤ n → (j%2=1 → n%2=1) → Grows L j :=
    fun hg => hm.not_ge (from_low h hw (by omega) h₂ h₃ hg)
  push Not at hh
  obtain ⟨j,hj,ha,hp,hg⟩ := hh
  obtain ⟨k,hk,hd⟩ := weak_witness (L := L) ha (not_le_of_gt hg)
  have := hy k
  exact ⟨j,by omega,by omega,hp,by omega,k,hk,hd⟩

omit [Fintype I] [LinearOrder I] in
theorem Pencil_short_localization {m : ℕ} (hn : 13 ≤ n) (T : Table K n m)
    (h : TrueTable T.w T.L) (hy : ∀ i, Live T i → n.choose 2 - y (T.L i) ≤ 8)
    (hm : m < 2^(n-1)) :
    n < 1024 ∧ ∃ j, 1 ≤ j ∧ j ≤ 3 ∧ (j%2=1 → n%2=1) ∧
      (j=1 → n < 52 ∧ ¬ Enough (parents T) 3) ∧
      ∃ i, weakSlice (parents T) j i ∧ 2*j < n.choose 2 - y (T.L i) := by
  obtain ⟨ht,hw,_,hc⟩ := reduced T h
  exact short_witness hn ht hw (fun i => hy i ((active_iff T _).mp i.property)) (hc.trans_lt hm)

end PermAllN.Wave93
