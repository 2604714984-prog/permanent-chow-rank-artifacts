module
public import PermAllN.Wave93B.NonStar
public import PermAllN.Wave93B.Nine

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

open UV
variable {F H O : Finset (Face n)}
def Ordinary7 (H : Finset (Face n)) := n.choose 2 - H.card < 7 ∨ NonStar H
theorem stabilize7 {j} (hf : ∀ S ∈ F, S.card = j) (hh : ∀ S ∈ H, S.card = 2)
    (ho : ∀ S ∈ O, S.card = j+2) (hc : Covers F H O) (hord : Ordinary7 H) :
    ∃ A B C : Finset (Face n), A.card = F.card ∧ B.card = H.card ∧ C.card = O.card ∧
      (∀ S ∈ A, S.card = j) ∧ (∀ S ∈ B, S.card = 2) ∧ (∀ S ∈ C, S.card = j+2) ∧
      Covers A B C ∧ Ordinary7 B ∧ Up B := by
  classical
  let R := fun A B C : Finset (Face n) => A.card = F.card ∧ B.card = H.card ∧ C.card = O.card ∧
      (∀ S ∈ A, S.card = j) ∧ (∀ S ∈ B, S.card = 2) ∧ (∀ S ∈ C, S.card = j+2) ∧ Covers A B C
  let D := univ.filter fun B => Ordinary7 B ∧ ∃ A C, R A B C
  obtain ⟨B,hB,hmax⟩ := exists_max_image D score
    ⟨H,mem_filter.mpr ⟨mem_univ _,hord,F,O,rfl,rfl,rfl,hf,hh,ho,hc⟩⟩
  obtain ⟨hb',A,C,ha,hb,hc',fa,fb,fc,he⟩ := (mem_filter.mp hB).2
  refine ⟨A,B,C,ha,hb,hc',fa,fb,fc,he,hb',?_⟩
  have heq (u v : Fin n) : (sh u v B).card = B.card := card_compression ..
  have mx (u v : Fin n) (h : Ordinary7 (sh u v B)) : score (sh u v B) ≤ score B :=
    hmax _ (mem_filter.mpr ⟨mem_univ _,h,sh u v A,sh u v C,
    (card_compression ..).trans ha,(card_compression ..).trans hb,(card_compression ..).trans hc',
    sh_level fa _ _,sh_level fb _ _,sh_level fc _ _,sh_cover he _ _⟩)

  by_cases hl : n.choose 2 - B.card < 7
  · intro S hs u v hv hu hw
    by_contra hn
    exact (improves hv hs hu hw hn).not_ge (mx u v (.inl (by rwa [heq])))
  have hsub : B ⊆ levels n 2 := fun _ h => mem_powersetCard.mpr ⟨subset_univ _,fb _ h⟩
  exact stable_nonstar (Or.resolve_left hb' hl) (by rw [card_sdiff_of_subset hsub,levels_card];omega)
    fun u v h => mx u v (.inr h)

def Four (h : Shape) := h = ⟨7,3,0⟩ ∨ h = ⟨6,4,0⟩ ∨
  h = ⟨5,5,0⟩ ∨ h = ⟨5,4,4⟩


theorem classifyFour (hn : 4 ≤ n) (hh : ∀ S ∈ H, S.card = 2)
    (hs : Ordinary7 H) (hu : Up H) (hm : n.choose 2 - H.card ≤ 7) : ∃ h, Four h ∧ GoodShape H h := by
  let a := (missing H ⟨0,by omega⟩).card
  let b := (missing H ⟨1,by omega⟩).card
  let c := (missing H ⟨2,by omega⟩).card
  let d := (missing H ⟨3,by omega⟩).card
  have he : a+b+c+d ≤ 7 := (rows_bound H hn hh).trans hm
  have aux (p q r : ℕ) (hf : Four ⟨p,q,r⟩)
      (hp : a < p) (hq : min a (b+1) < q ∨ b=0)
      (hr : min (min a (b+1)) (c+2) < r ∨ c=0 ∨ b ≤ 1) :
      ∃ h, Four h ∧ GoodShape H h := by
    refine ⟨_,hf,?_⟩
    intro x y hxy hx
    by_contra hy
    have h₀ : y.val ≤ a+0 := missing_lb hu hxy hy ⟨0,by omega⟩ (Nat.zero_le _)
    have h₁ : 1 ≤ x.val → y.val ≤ b+1 := fun h => missing_lb hu hxy hy ⟨1,by omega⟩ h
    have h₂ : 2 ≤ x.val → y.val ≤ c+2 := fun h => missing_lb hu hxy hy ⟨2,by omega⟩ h
    have h₃ : 3 ≤ x.val → y.val ≤ d+3 := fun h => missing_lb hu hxy hy ⟨3,by omega⟩ h
    simp only [Shape.cut] at hx
    split_ifs at hx <;> omega
  by_cases hb : b=0
  · have hlt : n.choose 2 - H.card < 7 := by
      rcases hs with h|h
      · exact h
      exfalso
      apply h ⟨0,by omega⟩
      intro x y hxy hx hy
      have xx : x.val ≠ 0 := fun e => hx (Fin.ext e)
      have yy : y.val ≠ 0 := fun e => hy (Fin.ext e)
      by_contra e
      rcases lt_or_gt_of_ne hxy with h'|h'
      · have := missing_lb hu h' e ⟨1,by omega⟩ (by change 1 ≤ x.val;omega)
        change y.val ≤ b+1 at this
        omega
      rw [pair_comm] at e
      have := missing_lb hu h' e ⟨1,by omega⟩ (by change 1 ≤ y.val;omega)
      change x.val ≤ b+1 at this
      omega
    have hel : a+b+c+d < 7 := lt_of_le_of_lt (rows_bound H hn hh) hlt
    exact aux 7 3 0 (by unfold Four;tauto) (by omega) (by omega) (by omega)
  by_cases ha : a ≥ 6 ∨ b=1
  · exact aux 7 3 0 (by unfold Four;tauto) (by omega) (by omega) (by omega)
  by_cases hc : c=0
  · by_cases hh' : b ≤ 2 ∨ a ≤ 3
    · exact aux 6 4 0 (by unfold Four;tauto) (by omega) (by omega) (by omega)
    exact aux 5 5 0 (by unfold Four;tauto) (by omega) (by omega) (by omega)
  exact aux 5 4 4 (by unfold Four;tauto) (by omega) (by omega) (by omega)

theorem first_shift (hf : ∀ S ∈ F, S.card=2) (ho : ∀ S ∈ O, S.card=4)
    (hc : Covers F H O) (hu : Up H) :
    ∃ A C : Finset (Face n), A.card=F.card ∧ C.card=O.card ∧
      (∀ S ∈ A, S.card=2) ∧ (∀ S ∈ C, S.card=4) ∧ Covers A H C ∧ Up A := by
  classical
  let D := univ.filter fun A : Finset (Face n) => ∃ C : Finset (Face n), A.card=F.card ∧ C.card=O.card ∧
      (∀ S ∈ A, S.card=2) ∧ (∀ S ∈ C, S.card=4) ∧ Covers A H C
  obtain ⟨A,ha,hmax⟩ := exists_max_image D score
    ⟨F,mem_filter.mpr ⟨mem_univ _,O,rfl,rfl,hf,ho,hc⟩⟩
  obtain ⟨C,ha,hc',fa,fc,he⟩ := (mem_filter.mp ha).2
  refine ⟨A,C,ha,hc',fa,fc,he,?_⟩
  intro S hs u v hv hu' hw
  by_contra hn
  apply (improves hv hs hu' hw hn).not_ge
  have eq : sh u v H = H := by
    apply eq_of_subset_of_card_le _ (card_compression ..).ge
    intro T ht
    rcases sh_cases ht with ⟨hm,_⟩|⟨hm,ht,hi⟩
    · exact hm
    have := hv.ne'
    convert hu _ hi u v hv (by simp [hv.ne']) (by simp) using 1
    ext; simp; grind
  have e := sh_cover he u v
  rw [eq] at e
  exact hmax _ (mem_filter.mpr ⟨mem_univ _,sh u v C,(card_compression ..).trans ha,
    (card_compression ..).trans hc',sh_level fa _ _,sh_level fc _ _,e⟩)

theorem first_missing {A : Finset (Face 10)} (ha : A.card < 45) (hu : Up A) :
    ({0,1} : Face 10) ∉ A := by
  have h : ¬ levels 10 2 ⊆ A := by
    intro he
    have e := card_le_card he
    rw [levels_card,show Nat.choose 10 2=45 by decide] at e
    omega
  obtain ⟨X,hX,h'⟩ := not_subset.mp h
  obtain ⟨x,y,hx,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hX).2
  rcases lt_or_gt_of_ne hx with hxy|hxy
  · exact down hu hxy h' (by decide) (by omega) (by omega)
  rw [pair_comm] at h'
  exact down hu hxy h' (by decide) (by omega) (by omega)

end PermAllN.Wave93B

