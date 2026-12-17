module
public import PermAllN.Wave93B.Young
public import PermAllN.Wave93B.Cuts

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    {w : I → K} {L : I → Parent K 11}

omit [DecidableEq I] in
theorem short_even (h : TrueTable w L) (Q : Finset I) (hq : Q.card=2) : subtotal L Q 6 ≤ 84 := by
  have h1 : kept L Q 1 ≤ 22 := (linear_cap L Q).trans (by omega)
  have h0 : kept L Q 0 ≤ 1 := by
    have e : kept L Q 0 + residual L Q 0 = 1 := kept_sum h Q 0
    omega
  have h2 : kept L Q 2 ≤ 74 := by
    by_contra! h'
    have hr : 75 ≤ kept L Q 2 := h'
    have := floor_kept (s := 22) (p := 83) (q := 190) (x := 10) h Q (by decide) hr
      (by decide : 1 ≤ 2) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel)
    omega
  have h4 : kept L Q 4 ≤ 9 := by
    by_contra! h'
    have hr : 10 ≤ kept L Q 4 := h'
    have := floor_kept (s := 22) (p := 33) (q := 238) (x := 5) h Q (by decide) hr
      (by decide : 1 ≤ 4) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel)
    omega
  have h6 : kept L Q 6 ≤ 0 := by
    by_contra! h'
    have hr : 1 ≤ kept L Q 6 := h'
    have := floor_kept (s := 22) (p := 20) (q := 256) (x := 1) h Q (by decide) hr
      (by decide : 1 ≤ 6) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel)
    omega
  change arm (kept L Q) 6 ≤ _
  simp only [arm_add,arm_zero];norm_num only [Nat.reduceAdd]
  omega

theorem bound125 (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (hb : (univ \ P).card ≤ 23) : residual L P 4 ≤ 125 := by
  by_contra! hh
  have hr : 126 ≤ (cornersB (chartSpace L P 4 7)).card := by
    rw [cornersB_card,chart_dim h P (by decide : 4+7=11)];omega
  let T := univ \ P
  change T.card ≤ 23 at hb
  have hs : 10000 ≤ subtotal L T 6 := by
    have hc (t) (ht : t ≤ 7) :
        (SubBoards (cornersB (chartSpace L P 4 7)) t).card ≤ kept L T t := by
      apply (descend_card h P (by decide : 4+7=11) ht).trans
      have e := residual_dual h P (Nat.sub_le 11 t)
      rwa [Nat.sub_sub_self (by omega : t ≤ 11)] at e
    have e := (Ferrers.floor126 board_sizes hr).trans (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (hc 2 (by decide)) (hc 4 (by decide))) (hc 6 (by decide))) (hc 0 (by decide)))
    change 10000 ≤ arm (kept L T) 6
    simp only [arm_add,arm_zero];norm_num only [Nat.reduceAdd];omega
  have hc : a L T 6 + tailM L P 5 ≤ T.card*462 := tail_cap h hw P (by decide : 5+6=11)
  have ht : 2 ≤ T.card := by
    have := extension_arm h hl (empty_subset T) 6 (by decide)
    have ez (j : ℕ) : a L ∅ j = 0 := by
      have e := Submodule.finrank_le ((W L j).map (project (∅ : Finset I)))
      rw [ambient_dim,Fintype.card_coe,card_empty,zero_mul] at e
      exact Nat.eq_zero_of_le_zero e
    have h0 : subtotal L ∅ 6 = 0 := by simp [subtotal,arm_add,arm_zero,ez]
    omega
  obtain ⟨Q,_,hq,_,he,_⟩ := tail_capacity h hw hl P (by decide : 5+6=11) (by decide) (by decide) 2 ht
  have ha := Nat.mul_le_mul_left T.card hs
  have hd := Nat.mul_le_mul_left T.card (short_even h Q hq)
  have hu := Nat.mul_le_mul_left (T.card-2) (show T.card*462 ≤ 10626 by omega)
  change T.card*subtotal L T 6 + (T.card-2)*tailM L P 5 ≤ T.card*subtotal L Q 6 +
    (T.card-2)*(T.card*462) at he
  omega

theorem limits_11_23 (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (hb : (univ \ P).card ≤ 23) : limits L P 0 0 2 125 :=
  ⟨bound_11_23_1 h hw hl P hb,bound_11_23_2 h hw hl P hb,
    bound_11_23_3 h hw hl P hb,bound125 h hw hl P hb⟩

end PermAllN.Wave93B

