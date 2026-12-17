module
public import PermAllN.Wave93B.Ten

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem price328 {m S U B : ℕ} (hm : m ≤ 328) (hl : 2 ≤ m)
    (hs : 119614 ≤ S) (hu : 31300 ≤ U) (hb : B ≤ 81)
    (e : m*S + (m-2)*U ≤ m*B + (m-2)*(m*462)) : False := by
  have hx := Nat.mul_le_mul_left m hs
  have hy := Nat.mul_le_mul_left (m-2) hu
  have hz := Nat.mul_le_mul_left m hb
  have hh := Nat.mul_le_mul_left (m-2) (show m*462 ≤ 151536 by omega)
  omega

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I] {w : I → K} {L : I → Parent K 11}

theorem four328 (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (hb : (univ \ P).card ≤ 328) : residual L P 4 ≤ 31299 := by
  by_contra! hh
  have hr : 31300 ≤ residual L P 4 := hh
  let T := univ \ P
  have hu : 31300 ≤ tailM L P 6 := by
    have a : residual L P 2 + residual L P 4 ≤ tailM L P 6 := two_tail h hl P (j := 2) (by decide)
    omega
  have hc : a L T 5 + tailM L P 6 ≤ T.card*462 := tail_cap h hw P (by decide : 6+5=11)
  have ht : 2 ≤ T.card := by omega
  obtain ⟨Q,_,hq,_,he,_⟩ := tail_capacity h hw hl P (by decide : 6+5=11) (by decide) (by decide) 2 ht
  apply price328 hb ht _ hu (two_subtotal h Q hq) he
  have r1 : 108 ≤ kept L T 1 :=
    (floor_board (s := 107) h P (by decide : 4+7=11) hr (by decide : 1 ≤ 7)
      (by decide) (by decide) (by decide) ok_11_7_1_13_138_120 (by decide +kernel)).trans
        (residual_dual h P (by decide : 10 ≤ 11))
  have r3 : 18387 ≤ kept L T 3 :=
    (floor_board (s := 18386) h P (by decide : 4+7=11) hr (by decide : 3 ≤ 7)
      (by decide) (by decide) (by decide) ok_11_7_3_68_216_330 (by decide +kernel)).trans
        (residual_dual h P (by decide : 8 ≤ 11))
  have r5 : 101119 ≤ kept L T 5 :=
    (floor_board (s := 101118) h P (by decide : 4+7=11) hr (by decide : 5 ≤ 7)
      (by decide) (by decide) (by decide) ok_11_7_5_148_247_330 (by decide +kernel)).trans
        (residual_dual h P (by decide : 6 ≤ 11))
  change 119614 ≤ arm (kept L T) 5
  simp only [arm_add,arm_one];norm_num only [Nat.reduceAdd];omega

theorem limits328 (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (hb : (univ \ P).card ≤ 328) : limits L P 6 371 5527 31299 :=
  ⟨bound_11_328_1 h hw hl P hb,bound_11_328_2 h hw hl P hb,
    bound_11_328_3 h hw hl P hb,four328 h hw hl P hb⟩

theorem Perm11_328 {m : ℕ} (T : Table K 11 m) (h : TrueTable T.w T.L)
    (hb : below T 46 ≤ 328) : 946 ≤ m := by
  obtain ⟨ht,hw,hl,hm⟩ := reduced T h
  let P := high (parents T) 46
  change (univ \ P).card ≤ 328 at hb
  have hp := nonempty_prefix (by decide) ht P (by rw [Dn_11];omega)
  have e := limits328 ht hw hl P hb
  unfold limits at e
  exact (threshold46 ht hw hl P hp (high_y _ _) (by unfold limits;omega)
    (rates46_proved P (high_y _ _))).trans hm

theorem Perm11_394 {m : ℕ} (T : Table K 11 m) (h : TrueTable T.w T.L)
    (hb : below T 47 ≤ 394) : 946 ≤ m := by
  obtain ⟨ht,hw,hl,hm⟩ := reduced T h
  let P := high (parents T) 47
  change (univ \ P).card ≤ 394 at hb
  have hp := nonempty_prefix (by decide) ht P (by rw [Dn_11];omega)
  have e := limits394 ht hw hl P hb
  unfold limits at e
  exact ((threshold47 ht hw hl P hp (high_y _ _)).2 (by unfold limits;omega)
    (rates47_proved P (high_y _ _))).trans hm

theorem Perm11_at_most_945 {m : ℕ} (T : Table K 11 m) (h : TrueTable T.w T.L)
    (hm : m ≤ 945) : 395 ≤ below T 47 ∧ 329 ≤ below T 46 := by
  constructor
  · by_contra! h'
    exact (Perm11_394 T h (by omega)).not_gt (by omega)
  by_contra! h'
  exact (Perm11_328 T h (by omega)).not_gt (by omega)

end PermAllN.Wave93B

