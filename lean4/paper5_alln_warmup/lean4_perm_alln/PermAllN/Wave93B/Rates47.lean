module
public import PermAllN.Wave93B.Low
public import PermAllN.Wave93B.Rates46
public import PermAllN.Wave93B.Slope900
public import PermAllN.Wave93B.Slope830
public import PermAllN.Wave93B.Slope740
public import PermAllN.Wave93B.Slope650
public import PermAllN.Wave93B.Slope644
public import PermAllN.Wave93B.Slope554

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

def Price47 (j u v : ℕ) := (j=1 ∧ u=137 ∧ v=10) ∨ (j=2 ∧ u=274 ∧ v=47) ∨
  (j=3 ∧ u=14 ∧ v=5) ∨ (j=4 ∧ u=7 ∧ v=5)

theorem graph47 {F H O : Finset (Face 11)} {j u v : ℕ} (r : Price47 j u v)
    (hf : ∀ S ∈ F, S.card = j) (hh : ∀ S ∈ H, S.card = 2)
    (ho : ∀ S ∈ O, S.card = j+2) (hc : Covers F H O) (hm : 47 ≤ H.card) :
    u * F.card ≤ v * O.card := by
  have hx : Nat.choose 11 2 - H.card ≤ 8 := by rw [show Nat.choose 11 2=55 by decide];omega
  by_cases hj : 3 ≤ j
  · rcases r with h|h|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · omega
    · omega
    · have e : 2 * 462 * F.card ≤ 2 * 165 * O.card + 0 * F.card :=
        low_growth (j := 3) (v := 0) (by decide) hf hh ho hc hx
      omega
    have hd : (levels 11 2 \ H).card ≤ 2*4 := by
      rw [card_sdiff_of_subset (show H ⊆ levels 11 2 from fun _ h => mem_powersetCard.mpr ⟨subset_univ _,hh _ h⟩),levels_card]
      exact hx
    have e : F.card * 462 ≤ O.card * 330 := match_shadow (by decide) hf ho hc hd
    omega
  have h : (j=1 ∧ u=137 ∧ v=10) ∨ (j=2 ∧ u=274 ∧ v=47) := by unfold Price47 at r;omega
  obtain ⟨A,B,C,ha,hb,hc',fa,fb,fc,he,hu⟩ := stabilize hf hh ho hc
  obtain ⟨h',hh',hg⟩ := classify8 (by decide) fb hu (by omega)
  rw [← ha,← hc']
  rcases hh' with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) slope900_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) slope900_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) slope830_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) slope830_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) slope740_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) slope740_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) slope650_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) slope650_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) slope644_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) slope644_2
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) slope554_1
  · exact fixed_flow fa fc he (by unfold Shape.sorted;decide) hg (by decide) slope554_2

variable {K I : Type*} [Field K] [Fintype I] {L : I → Parent K 11}

theorem prefix47 (P : Finset I) (hy : ∀ i ∈ P, 47 ≤ y (L i)) :
    137*a L P 1 ≤ 10*b L P 3 ∧ 274*a L P 2 ≤ 47*b L P 4 ∧
    14*a L P 3 ≤ 5*b L P 5 ∧ 7*a L P 4 ≤ 5*b L P 6 := by
  have he (j u v) (r : Price47 j u v) := apply_rate (j := j) (u := u) (v := v)
    P hy (fun {_ _ _} => graph47 r)
  exact ⟨he 1 _ _ (by unfold Price47;omega),he 2 _ _ (by unfold Price47;omega),
    he 3 _ _ (by unfold Price47;omega),he 4 _ _ (by unfold Price47;omega)⟩

end PermAllN.Wave93B

