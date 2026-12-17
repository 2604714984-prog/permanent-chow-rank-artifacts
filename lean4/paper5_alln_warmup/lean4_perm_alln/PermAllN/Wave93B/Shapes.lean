module
public import PermAllN.Wave93B.Transport

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

variable {H : Finset (Face n)}
def missing (H : Finset (Face n)) (i : Fin n) :=
  (levels n 2 \ H).filter fun e => i ∈ e ∧ ∀ j ∈ e, i ≤ j

theorem rows_bound (H : Finset (Face n)) (hn : 4 ≤ n)
    (hh : ∀ S ∈ H, S.card = 2) :
    (missing H ⟨0,by omega⟩).card + (missing H ⟨1,by omega⟩).card +
    (missing H ⟨2,by omega⟩).card + (missing H ⟨3,by omega⟩).card ≤ n.choose 2 - H.card := by
  have sub : H ⊆ levels n 2 := fun _ h => mem_powersetCard.mpr ⟨subset_univ _,hh _ h⟩
  rw [← levels_card,← card_sdiff_of_subset sub]
  have hd {i j : Fin n} (he : i.val ≠ j.val) : Disjoint (missing H i) (missing H j) := by
    apply disjoint_left.mpr
    intro e ha hb
    have a := (mem_filter.mp ha).2
    have b := (mem_filter.mp hb).2
    exact he (congrArg Fin.val (le_antisymm (a.2 _ b.1) (b.2 _ a.1)))
  rw [← card_union_of_disjoint (hd (by simp)),← card_union_of_disjoint
    (disjoint_union_left.mpr ⟨hd (by simp),hd (by simp)⟩),← card_union_of_disjoint
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd (by simp),hd (by simp)⟩,hd (by simp)⟩)]
  apply card_le_card
  repeat' first | apply union_subset | apply filter_subset

theorem down (hu : Up H) {x y i j : Fin n} (hxy : x < y) (hm : {x,y} ∉ H)
    (hij : i < j) (hi : i ≤ x) (hj : j ≤ y) : {i,j} ∉ H := by
  intro he
  have he' : ({i,y} : Face n) ∈ H := by
    rcases hj.eq_or_lt with rfl|hlt
    · exact he
    convert hu _ he y j hlt (by simp;omega) (by simp) using 1
    ext; simp; grind
  apply hm
  rcases hi.eq_or_lt with rfl|hlt
  · exact he'
  convert hu _ he' x i hlt (by simp;omega) (by simp) using 1
  ext; simp; grind

theorem missing_lb (hu : Up H) {x y : Fin n} (hxy : x < y) (hm : {x,y} ∉ H)
    (i : Fin n) (hi : i ≤ x) : y.val ≤ (missing H i).card + i.val := by
  have e : (Finset.Ioc i.val y.val).card ≤ (missing H i).card := by
    apply card_le_card_of_injOn (fun j => {i,⟨min j y.val,by omega⟩})
    · intro j hj
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hj
      let v : Fin n := ⟨min j y.val,by omega⟩
      have hv : i < v := by change i.val < min j y.val; omega
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
        change ({i,v} : Face n).card = 2; simp [hv.ne]⟩,down hu hxy hm hv hi (min_le_right j y.val)⟩,
        by simp,by change ∀ a ∈ ({i,v} : Face n), i ≤ a;simp [hv.le]⟩
    intro j hj k hk he
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hj
    obtain ⟨hc,hd⟩ := mem_Ioc.mp hk
    have e : (⟨min j y.val,by omega⟩ : Fin n) ∈ ({i,⟨min j y.val,by omega⟩} : Face n) := by simp
    dsimp only at he
    rw [he] at e
    simp [Fin.ext_iff] at e
    omega
  rw [Nat.card_Ioc] at e
  omega

def Fits8 (h : Shape) := h = ⟨9,0,0⟩ ∨ h = ⟨8,3,0⟩ ∨ h = ⟨7,4,0⟩ ∨
  h = ⟨6,5,0⟩ ∨ h = ⟨6,4,4⟩ ∨ h = ⟨5,5,4⟩

theorem classify8 (hn : 4 ≤ n) (hh : ∀ S ∈ H, S.card = 2)
    (hu : Up H) (hm : n.choose 2 - H.card ≤ 8) : ∃ h, Fits8 h ∧ GoodShape H h := by
  let a := (missing H ⟨0,by omega⟩).card
  let b := (missing H ⟨1,by omega⟩).card
  let c := (missing H ⟨2,by omega⟩).card
  let d := (missing H ⟨3,by omega⟩).card
  have he : a+b+c+d ≤ 8 := (rows_bound H hn hh).trans hm
  have aux (p q r : ℕ) (hf : Fits8 ⟨p,q,r⟩)
      (hp : a < p) (hq : min a (b+1) < q ∨ b=0)
      (hr : min (min a (b+1)) (c+2) < r ∨ c=0 ∨ b ≤ 1) :
      ∃ h, Fits8 h ∧ GoodShape H h := by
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
  · exact aux 9 0 0 (by unfold Fits8;tauto) (by omega) (by omega) (by omega)
  by_cases ha : a ≥ 7 ∨ b=1
  · exact aux 8 3 0 (by unfold Fits8;tauto) (by omega) (by omega) (by omega)
  by_cases hc : c=0
  · by_cases hh' : b ≤ 2 ∨ a ≤ 3
    · exact aux 7 4 0 (by unfold Fits8;tauto) (by omega) (by omega) (by omega)
    exact aux 6 5 0 (by unfold Fits8;tauto) (by omega) (by omega) (by omega)
  by_cases ha' : a ≥ 5
  · exact aux 6 4 4 (by unfold Fits8;tauto) (by omega) (by omega) (by omega)
  exact aux 5 5 4 (by unfold Fits8;tauto) (by omega) (by omega) (by omega)

end PermAllN.Wave93B

