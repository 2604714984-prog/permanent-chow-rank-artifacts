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

theorem one_price {m S U B : ℕ} (hm : m ≤ 104) (hl : 1 ≤ m)
    (hs : 70207 ≤ S) (hu : 11839 ≤ U) (hb : B ≤ 16)
    (e : m*S + (m-1)*U ≤ m*B + (m-1)*(m*792)) : False := by
  have hx := Nat.mul_le_mul_left m hs
  have hy := Nat.mul_le_mul_left (m-1) hu
  have hz := Nat.mul_le_mul_left m hb
  have hh := Nat.mul_le_mul_left (m-1) (show m*792 ≤ 82368 by omega)
  omega

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I] {w : I → K} {L : I → Parent K 12}

omit [DecidableEq I] in
theorem one_subtotal (h : TrueTable w L) (Q : Finset I) (hq : Q.card=1) : subtotal L Q 5 ≤ 16 := by
  have h1 : kept L Q 1 ≤ 12 := (linear_cap L Q).trans (by omega)
  have h3 : kept L Q 3 ≤ 4 := by
    by_contra! h'
    have hr : 5 ≤ kept L Q 3 := h'
    have := floor_kept (s := 12) (p := 44) (q := 212) (x := 4) h Q (by decide) hr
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


theorem selected3 (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (hb : (univ \ P).card ≤ 104) : residual L P 3 ≤ 67 := by
  by_contra! hh
  have hr : 68 ≤ residual L P 3 := hh
  let T := univ \ P
  have r1 : 99 ≤ residual L P 11 :=
    floor_board (s := 98) h P (by decide : 3+9=12) hr (by decide : 1 ≤ 9)
      (by decide) (by decide) (by decide) ok_12_9_1_6_131_10 (by decide +kernel)
  have r3 : 13565 ≤ residual L P 9 :=
    floor_board (s := 13564) h P (by decide : 3+9=12) hr (by decide : 3 ≤ 9)
      (by decide) (by decide) (by decide) ok_12_9_3_33_213_10 (by decide +kernel)
  have r5 : 56543 ≤ residual L P 7 :=
    floor_board (s := 56542) h P (by decide : 3+9=12) hr (by decide : 5 ≤ 9)
      (by decide) (by decide) (by decide) ok_12_9_5_56_186_10 (by decide +kernel)
  have r7 : 11771 ≤ residual L P 5 :=
    floor_board (s := 11770) h P (by decide : 3+9=12) hr (by decide : 7 ≤ 9)
      (by decide) (by decide) (by decide) ok_12_9_7_80_153_1 (by decide +kernel)
  have hu : 11839 ≤ tailM L P 7 := by
    have a : residual L P 3 + residual L P 5 ≤ tailM L P 7 := two_tail h hl P (j := 3) (by decide)
    omega
  have hc : a L T 5 + tailM L P 7 ≤ T.card*792 := tail_cap h hw P (by decide : 7+5=12)
  have ht : 1 ≤ T.card := by omega
  obtain ⟨Q,_,hq,_,he,_⟩ := tail_capacity h hw hl P (by decide : 7+5=12) (by decide) (by decide) 1 ht
  apply one_price hb ht _ hu (one_subtotal h Q hq) he
  have h1 : 99 ≤ kept L T 1 := r1.trans (residual_dual h P (by decide : 11 ≤ 12))
  have h3 : 13565 ≤ kept L T 3 := r3.trans (residual_dual h P (by decide : 9 ≤ 12))
  have h5 : 56543 ≤ kept L T 5 := r5.trans (residual_dual h P (by decide : 7 ≤ 12))
  change 70207 ≤ arm (kept L T) 5
  simp only [arm_add,arm_one];norm_num only [Nat.reduceAdd];omega

end PermAllN.Wave93B

