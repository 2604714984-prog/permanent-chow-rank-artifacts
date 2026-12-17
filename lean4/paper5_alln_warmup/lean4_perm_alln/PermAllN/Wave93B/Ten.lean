module
public import PermAllN.Wave93B.Eleven
public import PermAllN.Wave93B.LastFlow
public import PermAllN.Wave93B.Seven

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

open _root_.PermAllN.Wave93B.Star

theorem graph38 {F H O : Finset (Face 10)}
    (hf : ∀ S ∈ F, S.card=2) (hh : ∀ S ∈ H, S.card=2)
    (ho : ∀ S ∈ O, S.card=4) (hc : Covers F H O)
    (hm : 38 ≤ H.card) (hg : Ordinary7 H) (h : F.card < 45) :
    14*F.card ≤ 3*O.card := by
  obtain ⟨A,B,C,ha,hb,hc',fa,fb,fc,he,hs,hu⟩ := stabilize7 hf hh ho hc hg
  obtain ⟨sh,hh',hg⟩ := classifyFour (by decide) fb hs hu
    (by rw [show Nat.choose 10 2=45 by decide];omega)
  rw [← ha,← hc']
  rcases hh' with rfl|rfl|rfl|rfl
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) perfect730_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) perfect640_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) perfect550_2
  obtain ⟨U,V,hU,hV,fu,fv,hf',hu'⟩ := first_shift fa fc he hu
  rw [← hU,← hV]
  exact four_flow fu fv hf' hg (first_missing (by omega) hu')

variable {K I : Type*} [Field K] [CharZero K] [Fintype I]

omit [CharZero K] in
theorem sum_separate {L : I → Parent K n} {j k p q r v : ℕ}
    (P : Finset I) (hy : ∀ i ∈ P, k ≤ y (L i))
    (hl : ∀ i s, k ≤ y (L i) →
      p*inp L s i j + q*inp L s i (j+2) ≤ v*outp L s i (j+2) + r*outp L s i (j+4)) :
    p*a L P j + q*a L P (j+2) ≤ v*b L P (j+2) + r*b L P (j+4) := by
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
    rw [add_add_add_comm,add_add_add_comm (v*_)]
    exact Nat.add_le_add e h


theorem rates38_proved {L : I → Parent K 10} (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (hy : ∀ i ∈ P, 38 ≤ y (L i)) : rates38 L P := by
  obtain ⟨q,hq,hg⟩ := common L hl
  apply sum_separate (j:=2) (p:=28) (q:=3) (v:=6) (r:=3) P hy
  intro i S hi
  norm_num only [Nat.reduceAdd]
  have h6 : inp L S i 4 ≤ outp L S i 6 := slice_increase L S i 4 ⟨q,hq⟩ (hg i) (by decide)
  by_cases he : 3*outp L S i 4 < 14*inp L S i 2
  · have hlt : inp L S i 2 < 45 := by
      by_contra! h
      have h' : 210 ≤ outp L S i 4 := full_four L S i (by decide) h
      have h'' : inp L S i 2 ≤ 45 :=
        (Submodule.finrank_le _).trans (layer_finrank K 10 2).le
      omega
    have hh : 38 ≤ (leaders (Y (L i))).card := by rw [leaders_card];exact hi
    have hex : ¬Ordinary7 (leaders (Y (L i))) := by
      intro ho
      have h : 14*inp L S i 2 ≤ 3*outp L S i 4 := by
        have h := graph38 (fun _ h => leader_size h) (fun _ h => leader_size h)
          (fun _ h => leader_size h) (physical_cover L S i 2) hh ho
          (by rw [leaders_card];exact hlt)
        rwa [leaders_card,leaders_card] at h
      omega
    unfold Ordinary7 NonStar at hex
    push Not at hex
    obtain ⟨hd,t,ht⟩ := hex
    obtain ⟨B,ht',hH⟩ := recognize (fun _ h => leader_size h) ht
    have hb : B.card=7 := by
      have e := good_card ht' (by decide : 0 < 2)
      rw [← hH,show 2-1=1 by rfl,Nat.choose_one_right] at e
      rw [show Nat.choose 10 2=45 by decide] at e hd
      omega
    obtain ⟨ha,h4,h6',hb'⟩ := weak_slice L S i (by omega) ht' hb hH he
    rw [hb] at h6' hb'
    norm_num [Nat.choose] at ha h4 h6' hb'
    omega
  omega

theorem Perm10_72 {m : ℕ} (T : Table K 10 m) (h : TrueTable T.w T.L)
    (hb : below T 38 ≤ 72) : 512 ≤ m := by
  obtain ⟨ht,hw,hl,hm⟩ := reduced T h
  let P := high (parents T) 38
  change (univ \ P).card ≤ 72 at hb
  have hp := nonempty_prefix (by decide) ht P (by rw [Dn_10];omega)
  exact (threshold38 ht hw hl P hp (high_y _ _) (bound_10_72_2 ht hw hl P hb)
    (rates38_proved hl P (high_y _ _))).trans hm

end PermAllN.Wave93B

