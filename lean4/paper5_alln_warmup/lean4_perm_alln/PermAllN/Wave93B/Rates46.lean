module
public import PermAllN.Wave93B.Nine
public import PermAllN.Wave93B.Cut1000
public import PermAllN.Wave93B.Cut930
public import PermAllN.Wave93B.Cut840
public import PermAllN.Wave93B.Cut750
public import PermAllN.Wave93B.Cut660
public import PermAllN.Wave93B.Cut744
public import PermAllN.Wave93B.Cut654
public import PermAllN.Wave93B.Cut555

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

def FourRates (j u v : ℕ) := (j=1 ∧ u=129 ∧ v=10) ∨ (j=2 ∧ u=123 ∧ v=23) ∨
  (j=3 ∧ u=112 ∧ v=43) ∨ (j=4 ∧ u=56 ∧ v=41)

theorem graph46 {F H O : Finset (Face 11)} {j u v : ℕ} (r : FourRates j u v)
    (hf : ∀ S ∈ F, S.card = j) (hh : ∀ S ∈ H, S.card = 2)
    (ho : ∀ S ∈ O, S.card = j+2) (hc : Covers F H O) (hm : 46 ≤ H.card) :
    u * F.card ≤ v * O.card := by
  obtain ⟨A,B,C,ha,hb,hc',fa,fb,fc,he,hu⟩ := stabilize hf hh ho hc
  obtain ⟨h,hh',hg⟩ := classify9 (by decide) fb hu (by rw [show Nat.choose 11 2 = 55 by decide];omega)
  rw [← ha,← hc']
  rcases hh' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut1000_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut1000_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut1000_3
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut1000_4
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut930_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut930_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut930_3
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut930_4
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut840_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut840_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut840_3
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut840_4
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut750_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut750_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut750_3
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut750_4
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut660_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut660_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut660_3
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut660_4
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut744_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut744_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut744_3
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut744_4
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut654_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut654_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut654_3
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut654_4
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut555_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut555_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut555_3
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) cut555_4

variable {K I : Type*} [Field K] [Fintype I] {L : I → Parent K n}

theorem slice_increment [DecidableEq I] {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K (I → V)) (s : Finset I) (i : I) :
    finrank K (U.map (project (insert i s))) =
      finrank K (U.map (project s)) + finrank K (slice U s i) := by
  have := split_prefix s U
  have := split_prefix (insert i s) U
  have := split_slice U s i
  omega

theorem apply_rate {k j u v : ℕ} (P : Finset I) (hy : ∀ i ∈ P, k ≤ y (L i))
    (hg : ∀ {F H O : Finset (Face n)}, (∀ S ∈ F, S.card = j) → (∀ S ∈ H, S.card = 2) →
      (∀ S ∈ O, S.card = j+2) → Covers F H O → k ≤ H.card → u*F.card ≤ v*O.card) :
    u * a L P j ≤ v * b L P (j+2) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    have e := (Submodule.finrank_le ((W L j).map (project (∅ : Finset I))))
    rw [ambient_dim,Fintype.card_coe,card_empty,zero_mul] at e
    rw [a,Nat.eq_zero_of_le_zero e,mul_zero]
    exact Nat.zero_le _
  | @insert i s _ ih =>
    have hi := hy i (mem_insert_self ..)
    have h := hg (fun _ h => leader_size h) (fun _ h => leader_size h)
      (fun _ h => leader_size h) (physical_cover L s i j) (by rw [leaders_card];exact hi)
    rw [leaders_card,leaders_card] at h
    rw [a,b,slice_increment,slice_increment,mul_add,mul_add]
    exact Nat.add_le_add (ih (fun i h => hy i (mem_insert_of_mem h))) h

theorem rates46_proved {L : I → Parent K 11} (P : Finset I)
    (hy : ∀ i ∈ P, 46 ≤ y (L i)) : rates46 L P := by
  have he (j u v) (r : FourRates j u v) := apply_rate (j := j) (u := u) (v := v)
    P hy (fun {_ _ _} => graph46 r)
  exact ⟨he 1 _ _ (by unfold FourRates;omega),he 2 _ _ (by unfold FourRates;omega),
    he 3 _ _ (by unfold FourRates;omega),he 4 _ _ (by unfold FourRates;omega)⟩

end PermAllN.Wave93B

