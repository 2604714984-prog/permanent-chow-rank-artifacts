module
public import PermAllN.Wave93B.Shapes

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

def Fits9 (h : Shape) := h = ⟨10,0,0⟩ ∨
  h = ⟨9,3,0⟩ ∨
  h = ⟨8,4,0⟩ ∨
  h = ⟨7,5,0⟩ ∨
  h = ⟨6,6,0⟩ ∨
  h = ⟨7,4,4⟩ ∨
  h = ⟨6,5,4⟩ ∨
  h = ⟨5,5,5⟩


theorem classify9 {H : Finset (Face n)} (hn : 4 ≤ n) (hh : ∀ S ∈ H, S.card = 2)
    (hu : Up H) (hm : n.choose 2 - H.card ≤ 9) : ∃ h, Fits9 h ∧ GoodShape H h := by
  let a := (missing H ⟨0,by omega⟩).card
  let b := (missing H ⟨1,by omega⟩).card
  let c := (missing H ⟨2,by omega⟩).card
  let d := (missing H ⟨3,by omega⟩).card
  have he : a+b+c+d ≤ 9 := (rows_bound H hn hh).trans hm
  have aux (p q r : ℕ) (hf : Fits9 ⟨p,q,r⟩)
      (hp : a < p) (hq : min a (b+1) < q ∨ b=0)
      (hr : min (min a (b+1)) (c+2) < r ∨ c=0 ∨ b ≤ 1) :
      ∃ h, Fits9 h ∧ GoodShape H h := by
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
  · exact aux 10 0 0 (by unfold Fits9;tauto) (by omega) (by omega) (by omega)
  by_cases ha : a ≥ 8 ∨ b=1
  · exact aux 9 3 0 (by unfold Fits9;tauto) (by omega) (by omega) (by omega)
  by_cases hc : c=0
  · by_cases hh' : b ≤ 2 ∨ a ≤ 3
    · exact aux 8 4 0 (by unfold Fits9;tauto) (by omega) (by omega) (by omega)
    by_cases hh'' : b ≤ 3 ∨ a ≤ 4
    · exact aux 7 5 0 (by unfold Fits9;tauto) (by omega) (by omega) (by omega)
    exact aux 6 6 0 (by unfold Fits9;tauto) (by omega) (by omega) (by omega)
  by_cases ha' : a ≥ 6 ∨ b ≤ 2
  · exact aux 7 4 4 (by unfold Fits9;tauto) (by omega) (by omega) (by omega)
  by_cases ha'' : a ≥ 5
  · exact aux 6 5 4 (by unfold Fits9;tauto) (by omega) (by omega) (by omega)
  exact aux 5 5 5 (by unfold Fits9;tauto) (by omega) (by omega) (by omega)

theorem fixed_flow {F H O : Finset (Face n)} {j u v : ℕ} {h : Shape} {rs : List ℕ}
    (hf : ∀ S ∈ F, S.card = j) (ho : ∀ S ∈ O, S.card = j+2)
    (hc : Covers F H O) (hh : h.sorted) (hg : GoodShape H h) (hr : rs.sum ≤ n)
    (hp : Pass h rs n j (fun _ => u) (fun _ => v) 0) :
    u * F.card ≤ v * O.card := by
  obtain ⟨plan,hp⟩ := hp
  have e := check_sound (f := density (indicator F) 0 rs)
    (fun s => density_nn _ (fun _ => by unfold indicator;split <;> simp) _ _ _)
    (freq_nn O rs) (route_density hc hh hg hr) hp
  rw [cash _ hf hr _ (fun _ _ => rfl),cash _ ho hr (freq O rs) (fun _ h => ite_eq_right h.ne')] at e
  exact_mod_cast e

end PermAllN.Wave93B

