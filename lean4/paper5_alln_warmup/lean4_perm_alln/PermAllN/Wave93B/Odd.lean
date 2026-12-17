module
public import PermAllN.Wave93B.OneArrow
public import PermAllN.Wave93B.SelectTwelve

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

open _root_.PermAllN.Wave93B.Star
variable {K I : Type*} [Field K] [CharZero K] [Fintype I]

omit [CharZero K] in
theorem sum_double {L : I → Parent K n} {j k p q r : ℕ}
    (P : Finset I) (hy : ∀ i ∈ P, k ≤ y (L i))
    (hl : ∀ i s, k ≤ y (L i) →
      p*inp L s i j + q*inp L s i (j+2) ≤ q*outp L s i (j+2) + r*outp L s i (j+4)) :
    p*a L P j + q*a L P (j+2) ≤ q*b L P (j+2) + r*b L P (j+4) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    have hz (j : ℕ) : a L ∅ j = 0 := by
      have e := Submodule.finrank_le ((W L j).map (project (∅ : Finset I)))
      rw [ambient_dim,Fintype.card_coe,card_empty,zero_mul] at e
      exact Nat.eq_zero_of_le_zero e
    simp [hz]
  | @insert i S _ ih =>
    have h := hl i S (hy i (mem_insert_self ..))
    have e := ih (fun j h => hy j (mem_insert_of_mem h))
    simp only [a,b,slice_increment,mul_add]
    rw [add_add_add_comm,add_add_add_comm (q*_)]
    exact Nat.add_le_add e h

theorem odd11 {L : I → Parent K 11} (P : Finset I) (hy : ∀ i ∈ P, 47 ≤ y (L i)) :
    196*a L P 1 + 14*a L P 3 ≤ 14*b L P 3 + 5*b L P 5 := by
  apply sum_double (j:=1) P hy
  intro i S hi
  have hm : Nat.choose 11 2 - y (L i) ≤ 8 := by rw [show Nat.choose 11 2 = 55 by decide];omega
  by_cases he : 1*outp L S i 3 < 14*inp L S i 1
  · obtain ⟨ha,hb,hc⟩ := one_weak L S i (by omega) hm he
    rw [show Nat.choose 11 5=462 by decide,show Nat.choose 8 4=70 by decide] at hc
    norm_num only [Nat.reduceAdd]
    omega
  have e : 2*462*inp L S i 3 ≤ 2*165*outp L S i 5 + 0*inp L S i 3 :=
    low_local L i S (j:=3) (v:=0) (by omega) hm
  norm_num only [Nat.reduceAdd]
  omega

theorem odd12 {L : I → Parent K 12} (P : Finset I) (hy : ∀ i ∈ P, 58 ≤ y (L i)) :
    3546*a L P 1 + 198*a L P 3 ≤ 198*b L P 3 + 55*b L P 5 := by
  apply sum_double (j:=1) P hy
  intro i S hi
  have hm : Nat.choose 12 2 - y (L i) ≤ 8 := by rw [show Nat.choose 12 2 = 66 by decide];omega
  by_cases he : 11*outp L S i 3 < 197*inp L S i 1
  · obtain ⟨ha,hb,hc⟩ := one_weak L S i (by omega) hm he
    rw [show Nat.choose 12 5=792 by decide,show Nat.choose 8 4=70 by decide] at hc
    norm_num only [Nat.reduceAdd]
    omega
  have e : 2*792*inp L S i 3 ≤ 2*220*outp L S i 5 + 0*inp L S i 3 :=
    low_local L i S (j:=3) (v:=0) (by omega) hm
  norm_num only [Nat.reduceAdd]
  omega

theorem rates58_proved {L : I → Parent K 12} (P : Finset I) (hy : ∀ i ∈ P, 58 ≤ y (L i)) :
    rates58 L P := by
  have := odd12 P hy
  unfold rates58
  omega

theorem Perm12_104 {m : ℕ} (T : Table K 12 m) (h : TrueTable T.w T.L)
    (hb : below T 58 ≤ 104) : 2048 ≤ m := by
  obtain ⟨ht,hw,hl,hm⟩ := reduced T h
  exact (threshold58 ht hw hl _ (Nat.eq_zero_of_le_zero (bound_12_104_1 ht hw hl _ hb))
    (selected3 ht hw hl _ hb) (rates58_proved _ (high_y _ _))).trans hm

end PermAllN.Wave93B

