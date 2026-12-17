module
public import PermAllN.Wave93B.Plane
public import PermAllN.Wave93B.StarPoint

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

variable {I : Type*}

abbrev inp (L : I → Parent K n) (s : Finset I) (i : I) (j : ℕ) := finrank K (slice (W L j) s i)
abbrev outp (L : I → Parent K n) (s : Finset I) (i : I) (j : ℕ) := finrank K (slice (M L j) s i)

theorem slice_prod (L : I → Parent K n) (s : Finset I) (i : I) (j : ℕ) :
    ∀ x ∈ (slice (W L j) s i).map embedLayer, ∀ q ∈ imageY (L i),
      x ⋄ q ∈ (slice (M L (j+2)) s i).map embedLayer := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨q,hq,rfl⟩
  exact ⟨_,lift_slice L s i j hx hq,embedLayer_layerMul x q⟩

theorem missing8 {H : Finset (Face n)} (hh : ∀ S ∈ H, S.card=2)
    (hm : n.choose 2-H.card ≤ 8) (hn : ¬Ordinary H) :
    ∃ t B, t ∉ B ∧ B.card=8 ∧ H=good t B 2 := by
  unfold Ordinary NonStar at hn
  push Not at hn
  obtain ⟨hl,t,ht⟩ := hn
  obtain ⟨B,hb,rfl⟩ := recognize hh ht
  have e := good_card hb (by decide : 0 < 2)
  rw [show 2-1=1 by rfl,Nat.choose_one_right] at e
  exact ⟨t,B,hb,by omega,rfl⟩

theorem one_weak [CharZero K] {p q : ℕ} (L : I → Parent K n) (s : Finset I) (i : I)
    (hn : (n=11 ∧ p=14 ∧ q=1) ∨ (n=12 ∧ p=197 ∧ q=11))
    (hy : n.choose 2 - y (L i) ≤ 8) (hw : q*outp L s i 3 < p*inp L s i 1) :
    inp L s i 3 ≤ outp L s i 3 ∧ inp L s i 1+1=n ∧
      n.choose 5 ≤ outp L s i 5 + Nat.choose 8 4 := by
  let A := slice (W L 1) s i
  let O := slice (M L 3) s i
  let H := leaders (Wave93.Y (L i))
  have hc : Covers (leaders A) H (leaders O) := physical_cover L s i 1
  have hm : n.choose 2-H.card ≤ 8 := by unfold H;rw [leaders_card];exact hy
  have hw' : q*(leaders O).card < p*(leaders A).card := by rw [leaders_card,leaders_card];exact hw
  have hex : ¬ Ordinary H := by
    intro he
    rcases hn with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · have hu : 72*(leaders A).card ≤ 5*(leaders O).card := five_growth (j:=1) (by omega)
        (fun _ h => leader_size h) (fun _ h => leader_size h) (fun _ h => leader_size h) hc hm he
      omega
    exact hw'.not_ge (five_growth (j:=1) (by omega) (fun _ h => leader_size h)
      (fun _ h => leader_size h) (fun _ h => leader_size h) hc hm he)
  obtain ⟨t,B,ht,hb,hH⟩ := missing8 (fun _ h => leader_size h) hm hex
  unfold H at hc
  rw [hH] at hc
  obtain ⟨hA,h1⟩ := point_failure hn ht hb (fun _ h => leader_size h) hc hw'
  rw [leaders_card] at h1
  have h3 : good t B 3 ⊆ leaders O := extend ht (by decide : 0 < 1) (le_of_eq hA.symm) hc
  have h5 : good t B 5 ⊆ leaders (slice (M L 5) s i) := by
    apply extend (a:=3) (F := leaders (slice (W L 3) s i)) ht (by decide)
    · intro S h
      obtain ⟨x,hx,e⟩ := (mem_piv _ _).mp (h3 h)
      exact (mem_piv _ _).mpr ⟨x,Submodule.map_mono (slice_actual L s i 3).1 hx,e⟩
    rw [← hH];exact physical_cover L s i 3
  refine ⟨?_,h1,?_⟩
  · have hd : finrank K (remainder (O.map embedLayer) t B 3) < 6 := by
      have e : (good t B 3).card + finrank K (remainder (O.map embedLayer) t B 3) ≤ finrank K O := by
        rw [← dim_map embedLayer_injective O]; exact reserve h3
      have ec := good_card ht (by decide : 0 < 3)
      rw [hb] at ec
      rw [leaders_card,leaders_card] at hw'
      rcases hn with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
        norm_num [Nat.choose] at ec <;> omega
    have e := Submodule.finrank_mono ((Submodule.map_mono (slice_actual L s i 3).2).trans
      (actual_cube ht hb hA (Submodule.map_mono (slice_actual L s i 1).2) hH (slice_prod L s i 1) hd))
    rwa [dim_map embedLayer_injective,dim_map embedLayer_injective] at e
  have e := card_le_card h5
  rw [leaders_card] at e
  have ec := good_card ht (by decide : 0 < 5)
  rw [hb] at ec
  rw [← ec]
  exact Nat.add_le_add_right e _

end Star

end PermAllN.Wave93B

