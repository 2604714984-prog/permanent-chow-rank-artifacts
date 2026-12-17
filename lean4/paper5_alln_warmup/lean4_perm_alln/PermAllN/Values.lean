module
public import PermAllN.AppendixD

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

variable {K : Type*} [Field K] [CharZero K] {m : ℕ}
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem Dn_2 : Dn 2 = 2 := by decide +kernel

theorem Perm2_lower (T : Table K 2 m) (h : TrueTable T.w T.L) : 2 ≤ m :=
  Dn_2 ▸ ChowRank_ge_Dn (by decide) T h

theorem Dn_3 : Dn 3 = 4 := by decide +kernel

theorem Perm3_lower (T : Table K 3 m) (h : TrueTable T.w T.L) : 4 ≤ m :=
  Dn_3 ▸ ChowRank_ge_Dn (by decide) T h

theorem Dn_4 : Dn 4 = 8 := by decide +kernel

theorem Perm4_lower (T : Table K 4 m) (h : TrueTable T.w T.L) : 8 ≤ m :=
  Dn_4 ▸ ChowRank_ge_Dn (by decide) T h

theorem Dn_5 : Dn 5 = 13 := by decide +kernel

theorem Perm5_lower (T : Table K 5 m) (h : TrueTable T.w T.L) : 13 ≤ m :=
  Dn_5 ▸ ChowRank_ge_Dn (by decide) T h

theorem Dn_6 : Dn 6 = 31 := by decide +kernel

theorem Perm6_lower (T : Table K 6 m) (h : TrueTable T.w T.L) : 31 ≤ m :=
  Dn_6 ▸ ChowRank_ge_Dn (by decide) T h

theorem Dn_7 : Dn 7 = 50 := by decide +kernel

theorem Perm7_lower (T : Table K 7 m) (h : TrueTable T.w T.L) : 50 ≤ m :=
  Dn_7 ▸ ChowRank_ge_Dn (by decide) T h

theorem Dn_8 : Dn 8 = 115 := by decide +kernel

theorem Perm8_lower (T : Table K 8 m) (h : TrueTable T.w T.L) : 115 ≤ m :=
  Dn_8 ▸ ChowRank_ge_Dn (by decide) T h

theorem Dn_9 : Dn 9 = 193 := by decide +kernel

theorem Perm9_lower (T : Table K 9 m) (h : TrueTable T.w T.L) : 193 ≤ m :=
  Dn_9 ▸ ChowRank_ge_Dn (by decide) T h

theorem Dn_10 : Dn 10 = 440 := by decide +kernel

theorem Perm10_lower (T : Table K 10 m) (h : TrueTable T.w T.L) : 440 ≤ m :=
  Dn_10 ▸ ChowRank_ge_Dn (by decide) T h

theorem Dn_11 : Dn 11 = 764 := by decide +kernel

theorem Perm11_lower (T : Table K 11 m) (h : TrueTable T.w T.L) : 764 ≤ m :=
  Dn_11 ▸ ChowRank_ge_Dn (by decide) T h

theorem Dn_12 : Dn 12 = 1707 := by decide +kernel

theorem Perm12_lower (T : Table K 12 m) (h : TrueTable T.w T.L) : 1707 ≤ m :=
  Dn_12 ▸ ChowRank_ge_Dn (by decide) T h

end PermAllN
