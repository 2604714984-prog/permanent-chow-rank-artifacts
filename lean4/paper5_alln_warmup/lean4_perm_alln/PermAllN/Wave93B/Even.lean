module
public import PermAllN.Wave93B.TenFlow
public import PermAllN.Wave93B.Strong

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I] {w : I → K}

theorem plain10 {L : I → Parent K 10} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hy : ∀ i ∈ P, 38 ≤ y (L i)) (hb : (univ \ P).card ≤ 72) :
    510 ≤ Fintype.card I ∧ (65 ≤ b L P 2 → 512 ≤ Fintype.card I) := by
  have hp := nonempty_prefix (by decide) h P (by rw [Dn_10];omega)
  have hr := bound_10_72_2 h hw hl P hb
  have hg : 175 * a L P 2 ≤ 38 * b L P 4 := by
    apply apply_rate (j := 2) P hy
    intro F H O hf hh ho hc hm
    obtain ⟨A,B,C,ha,hb,hc',fa,fb,fc,he,hu⟩ := stabilize hf hh ho hc
    obtain ⟨h',hh',hg⟩ := classify7 (by decide) fb hu
      (by rw [show Nat.choose 10 2=45 by decide];omega)
    rw [← ha,← hc']
    rcases hh' with rfl|rfl|rfl|rfl|rfl
    · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) ten800_2
    · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) ten730_2
    · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) ten640_2
    · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) ten550_2
    · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) ten544_2
  have hk := extension_pay hl (empty_subset P) 4 (by decide)
  have hz : a L ∅ 4 = 0 := by
    have e := Submodule.finrank_le ((W L 4).map (project (∅ : Finset I)))
    rw [ambient_dim,Fintype.card_coe,card_empty,zero_mul] at e
    exact Nat.eq_zero_of_le_zero e
  norm_num only [Nat.reduceAdd] at hk
  obtain ⟨i,hi⟩ := hp
  have := (hy i hi).trans (prefix_two L P hi)
  have c : b L P 4 + b L P 6 + tailM L P 4 + tailM L P 6 + 44100 ≤
      Fintype.card I * 210 := pair_cap h hw P (by decide : 4+6=10)
  have t : residual L P 2 + residual L P 4 ≤ tailM L P 6 :=
    two_tail h hl P (j := 2) (by decide)
  have e : a L P 2 + residual L P 2 = 2025 + b L P 2 := (prefix_equations h P 2).2.1
  have f : a L P 4 + residual L P 4 = 44100 + b L P 4 := (prefix_equations h P 4).2.1
  have g : tailW L P 2 ≤ tailM L P 4 := tail_growth L hl P 2 (by decide)
  have := (prefix_equations h P 2).2.2
  constructor <;> intros <;> omega

theorem plain12 {L : I → Parent K 12} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hy : ∀ i ∈ P, 58 ≤ y (L i)) (hb : (univ \ P).card ≤ 104) :
    2047 ≤ Fintype.card I ∧ (2579 ≤ b L P 3 → 2048 ≤ Fintype.card I) := by
  have hr := bound_12_104_1 h hw hl P hb
  have hs := selected3 h hw hl P hb
  have h1 : 192 * a L P 1 ≤ 11 * b L P 3 := by
    apply apply_rate (j := 1) P hy
    intro F H O hf hh ho hc hm
    obtain ⟨A,B,C,ha,hb,hc',fa,fb,fc,he,hu⟩ := stabilize hf hh ho hc
    obtain ⟨h',hh',hg⟩ := classify8 (by decide) fb hu
      (by rw [show Nat.choose 12 2=66 by decide];omega)
    rw [← ha,← hc']
    rcases hh' with rfl|rfl|rfl|rfl|rfl|rfl
    · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) twelve900_1
    · have : 197*A.card ≤ 11*C.card := fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) dozen830_1
      omega
    · have : 197*A.card ≤ 11*C.card := fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) dozen740_1
      omega
    · have : 197*A.card ≤ 11*C.card := fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) dozen650_1
      omega
    · have : 197*A.card ≤ 11*C.card := fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) dozen644_1
      omega
    · have : 197*A.card ≤ 11*C.card := fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) dozen554_1
      omega
  have h3 : 18 * a L P 3 ≤ 5 * b L P 5 := by
    apply apply_rate (j := 3) P hy
    intro F H O hf hh ho hc hm
    have ht : Nat.choose 12 2-H.card ≤ 8 := by rw [show Nat.choose 12 2 = 66 by decide];omega
    have e : 2*792*F.card ≤ 2*220*O.card + 0*F.card :=
      low_growth (v := 0) (by omega) hf hh ho hc ht
    omega
  have c : width L 5 + width L 7 ≤ Fintype.card I * 792 + 627264 :=
    complementary h hw (by decide : 5+7=12)
  have d : width L 5 + 627264 ≤ width L 7 := (steps h hl 5).1 (by decide)
  have t : residual L P 1 + residual L P 3 ≤ tailM L P 5 :=
    two_tail h hl P (j := 1) (by decide)
  have e : a L P 1 + residual L P 1 = 144 + b L P 1 := (prefix_equations h P 1).2.1
  have f : a L P 3 + residual L P 3 = 48400 + b L P 3 := (prefix_equations h P 3).2.1
  have g : b L P 5 + tailM L P 5 = finrank K (M L 5) := split_prefix P (M L 5)
  have i : finrank K (M L 5) + 627264 = width L 5 := true_width h 5
  constructor <;> intros <;> omega

theorem Perm10_tail72 {m : ℕ} (T : Table K 10 m) (h : TrueTable T.w T.L) (hb : below T 38 ≤ 72) :
    510 ≤ m ∧ (65 ≤ b (parents T) (high (parents T) 38) 2 → 512 ≤ m) := by
  obtain ⟨ht,hw,hl,hm⟩ := reduced T h
  obtain ⟨ha,he⟩ := plain10 ht hw hl _ (high_y _ _) hb
  exact ⟨ha.trans hm,fun h' => (he h').trans hm⟩

theorem Perm12_tail104 {m : ℕ} (T : Table K 12 m) (h : TrueTable T.w T.L) (hb : below T 58 ≤ 104) :
    2047 ≤ m ∧ (2579 ≤ b (parents T) (high (parents T) 58) 3 → 2048 ≤ m) := by
  obtain ⟨ht,hw,hl,hm⟩ := reduced T h
  obtain ⟨ha,he⟩ := plain12 ht hw hl _ (high_y _ _) hb
  exact ⟨ha.trans hm,fun h' => (he h').trans hm⟩

end PermAllN.Wave93B

