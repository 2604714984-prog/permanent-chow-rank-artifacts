module
public import PermAllN.Wave93B.Residual

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I] {w : I → K}

theorem bound_10_72_2 {L : I → Parent K 10} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 72) : residual L P 2 ≤ 19 := by
  have e := pool h hw hl P hb (by decide : 6+4=10) (by decide) (by decide)
  simp only [arm_add,arm_zero,show Nat.choose 10 4 = 210 by decide] at e
  by_contra! hh
  have hr : 20 ≤ residual L P 2 := hh
  have r0 : 1 ≤ residual L P 10 :=
    floor_board (s := 0) h P (by decide : 2+8=10) hr (by decide : 0 ≤ 8)
      (by decide) (by decide) (by decide) ok_10_8_0_1_1_45 (by decide +kernel)
  have r2 : 1105 ≤ residual L P 8 :=
    floor_board (s := 1104) h P (by decide : 2+8=10) hr (by decide : 2 ≤ 8)
      (by decide) (by decide) (by decide) ok_10_8_2_27_236_9 (by decide +kernel)
  have r4 : 10921 ≤ residual L P 6 :=
    floor_board (s := 10920) h P (by decide : 2+8=10) hr (by decide : 4 ≤ 8)
      (by decide) (by decide) (by decide) ok_10_8_4_42_157_9 (by decide +kernel)
  have r6 : 3507 ≤ residual L P 4 :=
    floor_board (s := 3506) h P (by decide : 2+8=10) hr (by decide : 6 ≤ 8)
      (by decide) (by decide) (by decide) ok_10_8_6_128_256_9 (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

theorem bound_11_394_1 {L : I → Parent K 11} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 394) : residual L P 1 ≤ 12 := by
  have e := pool h hw hl P hb (by decide : 6+5=11) (by decide) (by decide)
  simp only [arm_add,arm_zero,arm_one,show Nat.choose 11 5 = 462 by decide] at e
  by_contra! hh
  have hr : 13 ≤ residual L P 1 := hh
  have r1 : 111 ≤ residual L P 10 :=
    floor_board (s := 110) h P (by decide : 1+10=11) hr (by decide : 1 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_1_6_151_1 (by decide +kernel)
  have r3 : 20244 ≤ residual L P 8 :=
    floor_board (s := 20243) h P (by decide : 1+10=11) hr (by decide : 3 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_3_34_256_11 (by decide +kernel)
  have r5 : 121438 ≤ residual L P 6 :=
    floor_board (s := 121437) h P (by decide : 1+10=11) hr (by decide : 5 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_5_45_178_11 (by decide +kernel)
  have r7 : 42492 ≤ residual L P 4 :=
    floor_board (s := 42491) h P (by decide : 1+10=11) hr (by decide : 7 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_7_108_256_11 (by decide +kernel)
  have r9 : 620 ≤ residual L P 2 :=
    floor_board (s := 619) h P (by decide : 1+10=11) hr (by decide : 9 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_9_182_256_11 (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

theorem bound_11_394_2 {L : I → Parent K 11} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 394) : residual L P 2 ≤ 595 := by
  have e := pool h hw hl P hb (by decide : 6+5=11) (by decide) (by decide)
  simp only [arm_add,arm_zero,arm_one,show Nat.choose 11 5 = 462 by decide] at e
  by_contra! hh
  have hr : 596 ≤ residual L P 2 := hh
  have r1 : 111 ≤ residual L P 10 :=
    floor_board (s := 110) h P (by decide : 2+9=11) hr (by decide : 1 ≤ 9)
      (by decide) (by decide) (by decide) ok_11_9_1_9_161_10 (by decide +kernel)
  have r3 : 20100 ≤ residual L P 8 :=
    floor_board (s := 20099) h P (by decide : 2+9=11) hr (by decide : 3 ≤ 9)
      (by decide) (by decide) (by decide) ok_11_9_3_34_182_55 (by decide +kernel)
  have r5 : 119797 ≤ residual L P 6 :=
    floor_board (s := 119796) h P (by decide : 2+9=11) hr (by decide : 5 ≤ 9)
      (by decide) (by decide) (by decide) ok_11_9_5_80_225_10 (by decide +kernel)
  have r7 : 41533 ≤ residual L P 4 :=
    floor_board (s := 41532) h P (by decide : 2+9=11) hr (by decide : 7 ≤ 9)
      (by decide) (by decide) (by decide) ok_11_9_7_108_182_55 (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

theorem bound_11_394_3 {L : I → Parent K 11} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 394) : residual L P 3 ≤ 7906 := by
  have e := pool h hw hl P hb (by decide : 5+6=11) (by decide) (by decide)
  simp only [arm_add,arm_zero,arm_one,show Nat.choose 11 6 = 462 by decide] at e
  by_contra! hh
  have hr : 7907 ≤ residual L P 3 := hh
  have r0 : 1 ≤ residual L P 11 :=
    floor_board (s := 0) h P (by decide : 3+8=11) hr (by decide : 0 ≤ 8)
      (by decide) (by decide) (by decide) ok_11_8_0_1_1_165 (by decide +kernel)
  have r2 : 2500 ≤ residual L P 9 :=
    floor_board (s := 2499) h P (by decide : 3+8=11) hr (by decide : 2 ≤ 8)
      (by decide) (by decide) (by decide) ok_11_8_2_38_246_165 (by decide +kernel)
  have r4 : 70829 ≤ residual L P 7 :=
    floor_board (s := 70828) h P (by decide : 3+8=11) hr (by decide : 4 ≤ 8)
      (by decide) (by decide) (by decide) ok_11_8_4_88_253_45 (by decide +kernel)
  have r6 : 100795 ≤ residual L P 5 :=
    floor_board (s := 100794) h P (by decide : 3+8=11) hr (by decide : 6 ≤ 8)
      (by decide) (by decide) (by decide) ok_11_8_6_142_234_45 (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

theorem bound_11_394_4 {L : I → Parent K 11} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 394) : residual L P 4 ≤ 41702 := by
  have e := pool h hw hl P hb (by decide : 6+5=11) (by decide) (by decide)
  simp only [arm_add,arm_zero,arm_one,show Nat.choose 11 5 = 462 by decide] at e
  by_contra! hh
  have hr : 41703 ≤ residual L P 4 := hh
  have r1 : 111 ≤ residual L P 10 :=
    floor_board (s := 110) h P (by decide : 4+7=11) hr (by decide : 1 ≤ 7)
      (by decide) (by decide) (by decide) ok_11_7_1_13_138_120 (by decide +kernel)
  have r3 : 20125 ≤ residual L P 8 :=
    floor_board (s := 20124) h P (by decide : 4+7=11) hr (by decide : 3 ≤ 7)
      (by decide) (by decide) (by decide) ok_11_7_3_68_216_330 (by decide +kernel)
  have r5 : 120090 ≤ residual L P 6 :=
    floor_board (s := 120089) h P (by decide : 4+7=11) hr (by decide : 5 ≤ 7)
      (by decide) (by decide) (by decide) ok_11_7_5_148_247_330 (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

theorem bound_11_328_1 {L : I → Parent K 11} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 328) : residual L P 1 ≤ 6 := by
  have e := pool h hw hl P hb (by decide : 6+5=11) (by decide) (by decide)
  simp only [arm_add,arm_zero,arm_one,show Nat.choose 11 5 = 462 by decide] at e
  by_contra! hh
  have hr : 7 ≤ residual L P 1 := hh
  have r1 : 109 ≤ residual L P 10 :=
    floor_board (s := 108) h P (by decide : 1+10=11) hr (by decide : 1 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_1_6_151_1 (by decide +kernel)
  have r3 : 18647 ≤ residual L P 8 :=
    floor_board (s := 18646) h P (by decide : 1+10=11) hr (by decide : 3 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_3_34_256_11 (by decide +kernel)
  have r5 : 103848 ≤ residual L P 6 :=
    floor_board (s := 103847) h P (by decide : 1+10=11) hr (by decide : 5 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_5_46_182_1 (by decide +kernel)
  have r7 : 32725 ≤ residual L P 4 :=
    floor_board (s := 32724) h P (by decide : 1+10=11) hr (by decide : 7 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_7_108_256_11 (by decide +kernel)
  have r9 : 399 ≤ residual L P 2 :=
    floor_board (s := 398) h P (by decide : 1+10=11) hr (by decide : 9 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_9_182_256_11 (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

theorem bound_11_328_2 {L : I → Parent K 11} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 328) : residual L P 2 ≤ 371 := by
  have e := pool h hw hl P hb (by decide : 6+5=11) (by decide) (by decide)
  simp only [arm_add,arm_zero,arm_one,show Nat.choose 11 5 = 462 by decide] at e
  by_contra! hh
  have hr : 372 ≤ residual L P 2 := hh
  have r1 : 108 ≤ residual L P 10 :=
    floor_board (s := 107) h P (by decide : 2+9=11) hr (by decide : 1 ≤ 9)
      (by decide) (by decide) (by decide) ok_11_9_1_9_161_10 (by decide +kernel)
  have r3 : 18405 ≤ residual L P 8 :=
    floor_board (s := 18404) h P (by decide : 2+9=11) hr (by decide : 3 ≤ 9)
      (by decide) (by decide) (by decide) ok_11_9_3_34_182_55 (by decide +kernel)
  have r5 : 101312 ≤ residual L P 6 :=
    floor_board (s := 101311) h P (by decide : 2+9=11) hr (by decide : 5 ≤ 9)
      (by decide) (by decide) (by decide) ok_11_9_5_80_225_10 (by decide +kernel)
  have r7 : 31400 ≤ residual L P 4 :=
    floor_board (s := 31399) h P (by decide : 2+9=11) hr (by decide : 7 ≤ 9)
      (by decide) (by decide) (by decide) ok_11_9_7_108_182_55 (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

theorem bound_11_328_3 {L : I → Parent K 11} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 328) : residual L P 3 ≤ 5527 := by
  have e := pool h hw hl P hb (by decide : 5+6=11) (by decide) (by decide)
  simp only [arm_add,arm_zero,arm_one,show Nat.choose 11 6 = 462 by decide] at e
  by_contra! hh
  have hr : 5528 ≤ residual L P 3 := hh
  have r0 : 1 ≤ residual L P 11 :=
    floor_board (s := 0) h P (by decide : 3+8=11) hr (by decide : 0 ≤ 8)
      (by decide) (by decide) (by decide) ok_11_8_0_1_1_165 (by decide +kernel)
  have r2 : 2365 ≤ residual L P 9 :=
    floor_board (s := 2364) h P (by decide : 3+8=11) hr (by decide : 2 ≤ 8)
      (by decide) (by decide) (by decide) ok_11_8_2_21_136_45 (by decide +kernel)
  have r4 : 62538 ≤ residual L P 7 :=
    floor_board (s := 62537) h P (by decide : 3+8=11) hr (by decide : 4 ≤ 8)
      (by decide) (by decide) (by decide) ok_11_8_4_88_253_45 (by decide +kernel)
  have r6 : 81117 ≤ residual L P 5 :=
    floor_board (s := 81116) h P (by decide : 3+8=11) hr (by decide : 6 ≤ 8)
      (by decide) (by decide) (by decide) ok_11_8_6_142_234_45 (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

theorem bound_11_328_4 {L : I → Parent K 11} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 328) : residual L P 4 ≤ 31499 := by
  have e := pool h hw hl P hb (by decide : 6+5=11) (by decide) (by decide)
  simp only [arm_add,arm_zero,arm_one,show Nat.choose 11 5 = 462 by decide] at e
  by_contra! hh
  have hr : 31500 ≤ residual L P 4 := hh
  have r1 : 108 ≤ residual L P 10 :=
    floor_board (s := 107) h P (by decide : 4+7=11) hr (by decide : 1 ≤ 7)
      (by decide) (by decide) (by decide) ok_11_7_1_13_138_120 (by decide +kernel)
  have r3 : 18424 ≤ residual L P 8 :=
    floor_board (s := 18423) h P (by decide : 4+7=11) hr (by decide : 3 ≤ 7)
      (by decide) (by decide) (by decide) ok_11_7_3_68_216_330 (by decide +kernel)
  have r5 : 101506 ≤ residual L P 6 :=
    floor_board (s := 101505) h P (by decide : 4+7=11) hr (by decide : 5 ≤ 7)
      (by decide) (by decide) (by decide) ok_11_7_5_148_247_330 (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

theorem bound_11_23_1 {L : I → Parent K 11} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 23) : residual L P 1 ≤ 0 := by
  have e := pool h hw hl P hb (by decide : 6+5=11) (by decide) (by decide)
  simp only [arm_add,arm_zero,arm_one,show Nat.choose 11 5 = 462 by decide] at e
  by_contra! hh
  have hr : 1 ≤ residual L P 1 := hh
  have r1 : 100 ≤ residual L P 10 :=
    floor_board (s := 99) h P (by decide : 1+10=11) hr (by decide : 1 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_1_10_256_1 (by decide +kernel)
  have r3 : 14400 ≤ residual L P 8 :=
    floor_board (s := 14399) h P (by decide : 1+10=11) hr (by decide : 3 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_3_33_256_1 (by decide +kernel)
  have r5 : 63504 ≤ residual L P 6 :=
    floor_board (s := 63503) h P (by decide : 1+10=11) hr (by decide : 5 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_5_64_256_1 (by decide +kernel)
  have r7 : 14400 ≤ residual L P 4 :=
    floor_board (s := 14399) h P (by decide : 1+10=11) hr (by decide : 7 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_7_107_256_1 (by decide +kernel)
  have r9 : 100 ≤ residual L P 2 :=
    floor_board (s := 99) h P (by decide : 1+10=11) hr (by decide : 9 ≤ 10)
      (by decide) (by decide) (by decide) ok_11_10_9_181_256_1 (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

theorem bound_11_23_2 {L : I → Parent K 11} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 23) : residual L P 2 ≤ 0 := by
  have e := pool h hw hl P hb (by decide : 6+5=11) (by decide) (by decide)
  simp only [arm_add,arm_zero,arm_one,show Nat.choose 11 5 = 462 by decide] at e
  by_contra! hh
  have hr : 1 ≤ residual L P 2 := hh
  have r1 : 81 ≤ residual L P 10 :=
    floor_board (s := 80) h P (by decide : 2+9=11) hr (by decide : 1 ≤ 9)
      (by decide) (by decide) (by decide) ok_11_9_1_11_256_1 (by decide +kernel)
  have r3 : 7056 ≤ residual L P 8 :=
    floor_board (s := 7055) h P (by decide : 2+9=11) hr (by decide : 3 ≤ 9)
      (by decide) (by decide) (by decide) ok_11_9_3_39_256_1 (by decide +kernel)
  have r5 : 15876 ≤ residual L P 6 :=
    floor_board (s := 15875) h P (by decide : 2+9=11) hr (by decide : 5 ≤ 9)
      (by decide) (by decide) (by decide) ok_11_9_5_77_256_1 (by decide +kernel)
  have r7 : 1296 ≤ residual L P 4 :=
    floor_board (s := 1295) h P (by decide : 2+9=11) hr (by decide : 7 ≤ 9)
      (by decide) (by decide) (by decide) ok_11_9_7_133_256_1 (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

theorem bound_12_104_1 {L : I → Parent K 12} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 104) : residual L P 1 ≤ 0 := by
  have e := pool h hw hl P hb (by decide : 7+5=12) (by decide) (by decide)
  simp only [arm_add,arm_one,show Nat.choose 12 5 = 792 by decide] at e
  by_contra! hh
  have hr : 1 ≤ residual L P 1 := hh
  have r1 : 121 ≤ residual L P 11 :=
    floor_board (s := 120) h P (by decide : 1+11=12) hr (by decide : 1 ≤ 11)
      (by decide) (by decide) (by decide) ok_12_11_1_8_256_1 (by decide +kernel)
  have r3 : 27225 ≤ residual L P 9 :=
    floor_board (s := 27224) h P (by decide : 1+11=12) hr (by decide : 3 ≤ 11)
      (by decide) (by decide) (by decide) ok_12_11_3_29_256_1 (by decide +kernel)
  have r5 : 213444 ≤ residual L P 7 :=
    floor_board (s := 213443) h P (by decide : 1+11=12) hr (by decide : 5 ≤ 11)
      (by decide) (by decide) (by decide) ok_12_11_5_55_256_1 (by decide +kernel)
  have r7 : 108900 ≤ residual L P 5 :=
    floor_board (s := 108899) h P (by decide : 1+11=12) hr (by decide : 7 ≤ 11)
      (by decide) (by decide) (by decide) ok_12_11_7_90_256_1 (by decide +kernel)
  have r9 : 3025 ≤ residual L P 3 :=
    floor_board (s := 3024) h P (by decide : 1+11=12) hr (by decide : 9 ≤ 11)
      (by decide) (by decide) (by decide) ok_12_11_9_142_256_1 (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

theorem bound_12_104_3 {L : I → Parent K 12} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 104) : residual L P 3 ≤ 68 := by
  have e := pool h hw hl P hb (by decide : 7+5=12) (by decide) (by decide)
  simp only [arm_add,arm_one,show Nat.choose 12 5 = 792 by decide] at e
  by_contra! hh
  have hr : 69 ≤ residual L P 3 := hh
  have r1 : 99 ≤ residual L P 11 :=
    floor_board (s := 98) h P (by decide : 3+9=12) hr (by decide : 1 ≤ 9)
      (by decide) (by decide) (by decide) ok_12_9_1_6_131_10 (by decide +kernel)
  have r3 : 13596 ≤ residual L P 9 :=
    floor_board (s := 13595) h P (by decide : 3+9=12) hr (by decide : 3 ≤ 9)
      (by decide) (by decide) (by decide) ok_12_9_3_33_213_10 (by decide +kernel)
  have r5 : 56792 ≤ residual L P 7 :=
    floor_board (s := 56791) h P (by decide : 3+9=12) hr (by decide : 5 ≤ 9)
      (by decide) (by decide) (by decide) ok_12_9_5_56_186_10 (by decide +kernel)
  have r7 : 11861 ≤ residual L P 5 :=
    floor_board (s := 11860) h P (by decide : 3+9=12) hr (by decide : 7 ≤ 9)
      (by decide) (by decide) (by decide) ok_12_9_7_80_153_1 (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

end PermAllN.Wave93B

