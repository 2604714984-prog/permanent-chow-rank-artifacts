module
public import PermAllN.Wave93B.DualBoards
public import PermAllN.Wave93B.SmallPools

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem two_price {m S U B : ℕ} (hm : m ≤ 394) (hl : 2 ≤ m)
    (hs : 139928 ≤ S) (hu : 41491 ≤ U) (hb : B ≤ 81)
    (e : m*S + (m-2)*U ≤ m*B + (m-2)*(m*462)) : False := by
  have hx := Nat.mul_le_mul_left m hs
  have hy := Nat.mul_le_mul_left (m-2) hu
  have hz := Nat.mul_le_mul_left m hb
  have hh := Nat.mul_le_mul_left (m-2) (show m*462 ≤ 182028 by omega)
  omega

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I] {w : I → K} {L : I → Parent K 11}

omit [DecidableEq I] in
theorem two_subtotal (h : TrueTable w L) (Q : Finset I) (hq : Q.card=2) : subtotal L Q 5 ≤ 81 := by
  have h1 : kept L Q 1 ≤ 22 := (linear_cap L Q).trans (by omega)
  have h3 : kept L Q 3 ≤ 59 := by
    by_contra! h'
    have hr : 60 ≤ kept L Q 3 := h'
    have := floor_kept (s := 22) (p := 47) (q := 193) (x := 4) h Q (by decide) hr
      (by decide : 1 ≤ 3) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel)
    omega
  have h5 : kept L Q 5 ≤ 0 := by
    by_contra! h'
    have hr : 1 ≤ kept L Q 5 := h'
    have := floor_kept (s := 24) (p := 26) (q := 256) (x := 1) h Q (by decide) hr
      (by decide : 1 ≤ 5) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel)
    omega
  change arm (kept L Q) 5 ≤ _
  simp only [arm_add,arm_one];norm_num only [Nat.reduceAdd]
  omega

theorem selected4 (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (hb : (univ \ P).card ≤ 394) : residual L P 4 ≤ 41490 := by
  by_contra! hh
  have hr : 41491 ≤ residual L P 4 := hh
  let T := univ \ P
  have hu : 41491 ≤ tailM L P 6 := by
    have a : residual L P 2 + residual L P 4 ≤ tailM L P 6 := two_tail h hl P (j := 2) (by decide)
    omega
  have hc : a L T 5 + tailM L P 6 ≤ T.card*462 := tail_cap h hw P (by decide : 6+5=11)
  have ht : 2 ≤ T.card := by omega
  obtain ⟨Q,_,hq,_,he,_⟩ := tail_capacity h hw hl P (by decide : 6+5=11) (by decide) (by decide) 2 ht
  apply two_price hb ht _ hu (two_subtotal h Q hq) he
  have r1 : 111 ≤ kept L T 1 :=
    (floor_board (s := 110) h P (by decide : 4+7=11) hr (by decide : 1 ≤ 7)
      (by decide) (by decide) (by decide) ok_11_7_1_13_138_120 (by decide +kernel)).trans
        (residual_dual h P (by decide : 10 ≤ 11))
  have r3 : 20093 ≤ kept L T 3 :=
    (floor_board (s := 20092) h P (by decide : 4+7=11) hr (by decide : 3 ≤ 7)
      (by decide) (by decide) (by decide) ok_11_7_3_68_216_330 (by decide +kernel)).trans
        (residual_dual h P (by decide : 8 ≤ 11))
  have r5 : 119724 ≤ kept L T 5 :=
    (floor_board (s := 119723) h P (by decide : 4+7=11) hr (by decide : 5 ≤ 7)
      (by decide) (by decide) (by decide) ok_11_7_5_148_247_330 (by decide +kernel)).trans
        (residual_dual h P (by decide : 6 ≤ 11))
  change 139928 ≤ arm (kept L T) 5
  simp only [arm_add,arm_one];norm_num only [Nat.reduceAdd];omega

theorem limits394 (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (hb : (univ \ P).card ≤ 394) : limits L P 11 580 7807 41490 := by
  have e := selected4 h hw hl P hb
  have h4 : kept L P 4 + residual L P 4 = 108900 := kept_sum h P 4
  have hr : 67410 ≤ kept L P 4 := by omega
  have r1 : 110 ≤ kept L P 1 :=
    floor_kept (s := 109) (p := 31) (q := 147) (x := 330) h P (by decide) hr
      (by decide : 1 ≤ 4) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : kept L P 1 + residual L P 1 = 121 := kept_sum h P 1
  have r2 : 2445 ≤ kept L P 2 :=
    floor_kept (s := 2444) (p := 107) (q := 241) (x := 330) h P (by decide) hr
      (by decide : 2 ≤ 4) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 : kept L P 2 + residual L P 2 = 3025 := kept_sum h P 2
  have r3 : 19418 ≤ kept L P 3 :=
    floor_kept (s := 19417) (p := 155) (q := 220) (x := 210) h P (by decide) hr
      (by decide : 3 ≤ 4) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 : kept L P 3 + residual L P 3 = 27225 := kept_sum h P 3
  unfold limits
  omega

end PermAllN.Wave93B

