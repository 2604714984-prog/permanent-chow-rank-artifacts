module
public import PermAllN.Wave93B.Tiny

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I] {w : I → K}

theorem bound_11_23_3 {L : I → Parent K 11} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 23) : residual L P 3 ≤ 2 := by
  have e := pool h hw hl P hb (by decide : 5+6=11) (by decide) (by decide)
  simp only [arm_add,arm_zero,arm_one,show Nat.choose 11 6 = 462 by decide] at e
  by_contra! hh
  have hr : 3 ≤ residual L P 3 := hh
  have r2 : 1008 ≤ residual L P 9 :=
    floor_small (p := 8) (q := 35) (x := 1) (s := 1007) h P (by decide : 3+8=11) hr (by decide : 2 ≤ 8)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have r4 : 8400 ≤ residual L P 7 :=
    floor_small (p := 26) (q := 53) (x := 1) (s := 8399) h P (by decide : 3+8=11) hr (by decide : 4 ≤ 8)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have r6 : 1790 ≤ residual L P 5 :=
    floor_small (p := 52) (q := 69) (x := 3) (s := 1789) h P (by decide : 3+8=11) hr (by decide : 6 ≤ 8)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

theorem bound_11_23_4 {L : I → Parent K 11} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hb : (univ \ P).card ≤ 23) : residual L P 4 ≤ 210 := by
  have e := pool h hw hl P hb (by decide : 5+6=11) (by decide) (by decide)
  simp only [arm_add,arm_zero,arm_one,show Nat.choose 11 6 = 462 by decide] at e
  by_contra! hh
  have hr : 211 ≤ residual L P 4 := hh
  have r2 : 957 ≤ residual L P 9 :=
    floor_board (p := 42) (q := 251) (x := 36) (s := 956) h P (by decide : 4+7=11) hr (by decide : 2 ≤ 7)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have r4 : 7811 ≤ residual L P 7 :=
    floor_board (p := 68) (q := 174) (x := 36) (s := 7810) h P (by decide : 4+7=11) hr (by decide : 4 ≤ 7)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have r6 : 1874 ≤ residual L P 5 :=
    floor_board (p := 168) (q := 230) (x := 36) (s := 1873) h P (by decide : 4+7=11) hr (by decide : 6 ≤ 7)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num only [Nat.reduceSub,Nat.reduceAdd] at e
  omega

end PermAllN.Wave93B

