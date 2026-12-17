module
public import PermAllN.Wave93B.Stable
public import PermAllN.Wave93B.Rates47
public import PermAllN.Wave93B.Best830
public import PermAllN.Wave93B.Best740
public import PermAllN.Wave93B.Best650
public import PermAllN.Wave93B.Best644
public import PermAllN.Wave93B.Best554

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

theorem five_growth {j u v : ℕ} (r : (n=11 ∧ j=1 ∧ u=72 ∧ v=5) ∨
    (n=11 ∧ j=2 ∧ u=329 ∧ v=55) ∨ (n=12 ∧ j=1 ∧ u=197 ∧ v=11))
    {F H O : Finset (Face n)} (hf : ∀ S ∈ F, S.card = j) (hh : ∀ S ∈ H, S.card = 2)
    (ho : ∀ S ∈ O, S.card = j+2) (hc : Covers F H O) (hm : n.choose 2-H.card ≤ 8)
    (hg : Ordinary H) : u * F.card ≤ v * O.card := by
  obtain ⟨A,B,C,ha,hb,hc',fa,fb,fc,he,hs,hu⟩ := stabilize_good hf hh ho hc hg
  obtain ⟨h,hh',hg'⟩ := classifyFive (by omega) fb hs hu (by omega)
  rw [← ha,← hc']
  rcases hh' with rfl|rfl|rfl|rfl|rfl <;>
    rcases r with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) best830_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) best830_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) dozen830_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) best740_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) best740_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) dozen740_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) best650_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) best650_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) dozen650_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) best644_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) best644_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) dozen644_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) best554_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) best554_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg' (by decide) dozen554_1

variable {K I : Type*} [Field K] [Fintype I] {L : I → Parent K n}

def Regular (L : I → Parent K n) (P : Finset I) :=
  ∀ i ∈ P, Ordinary (leaders (Y (L i)))

theorem five_prefix {j u v : ℕ} (r : (n=11 ∧ j=1 ∧ u=72 ∧ v=5) ∨
    (n=11 ∧ j=2 ∧ u=329 ∧ v=55) ∨ (n=12 ∧ j=1 ∧ u=197 ∧ v=11))
    (P : Finset I) (hy : ∀ i ∈ P, n.choose 2-y (L i) ≤ 8)
    (hs : Regular L P) : u * a L P j ≤ v * b L P (j+2) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    have e := (Submodule.finrank_le ((W L j).map (project (∅ : Finset I))))
    rw [ambient_dim,Fintype.card_coe,card_empty,zero_mul] at e
    rw [a,Nat.eq_zero_of_le_zero e,mul_zero]
    exact Nat.zero_le _
  | @insert i s _ ih =>
    have h := five_growth r (fun _ h => leader_size h) (fun _ h => leader_size h)
      (fun _ h => leader_size h) (physical_cover L s i j)
      (by rw [leaders_card];exact hy i (mem_insert_self ..)) (hs i (mem_insert_self ..))
    rw [leaders_card,leaders_card] at h
    rw [a,b,slice_increment,slice_increment,mul_add,mul_add]
    exact Nat.add_le_add (ih (fun i h => hy i (mem_insert_of_mem h))
      (fun i h => hs i (mem_insert_of_mem h))) h

theorem rates58_regular {L : I → Parent K 12} (P : Finset I)
    (hy : ∀ i ∈ P, 58 ≤ y (L i)) (hs : Regular L P) : rates58 L P := by
  have h1 := five_prefix (j := 1) (u := 197) (v := 11) (by omega) P
    (fun i h => show Nat.choose 12 2-y (L i) ≤ 8 by
      have := hy i h;rw [show Nat.choose 12 2 = 66 by decide];omega) hs
  have h3 : 18 * a L P 3 ≤ 5 * b L P 5 := by
    apply apply_rate (j := 3) P hy
    intro F H O hf hh ho hc hm
    have ht : Nat.choose 12 2-H.card ≤ 8 := by rw [show Nat.choose 12 2 = 66 by decide];omega
    have e : 2*792*F.card ≤ 2*220*O.card + 0*F.card :=
      low_growth (v := 0) (by omega) hf hh ho hc ht
    omega
  norm_num only [Nat.reduceAdd] at h1
  unfold rates58
  omega

end PermAllN.Wave93B

