module
public import PermAllN.Triangle

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

namespace Six
open MvPolynomial

variable {K I : Type*} [Field K] {n : ℕ}

def space (P : Parent K n) (S : Finset (Fin n)) : Forms K n :=
  Submodule.span K (P '' (S : Set (Fin n)))

theorem slot_mem (P : Parent K n) {S : Finset (Fin n)} {i} (hi : i ∈ S) :
    P i ∈ space P S := Submodule.subset_span ⟨i,hi,rfl⟩

theorem space_mono (P : Parent K n) {S T : Finset (Fin n)} (h : S ⊆ T) :
    space P S ≤ space P T := Submodule.span_mono (Set.image_mono h)

def essential (P : Parent K n) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => P i ∉ space P (univ.erase i)

theorem mem_essential (P : Parent K n) (i) :
    i ∈ essential P ↔ P i ∉ space P (univ.erase i) := by
  classical
  simp [essential]

theorem extend_right (D : Op K n 2) (P : Parent K n) (S : Finset (Fin n)) (u : Cell n → K)
    (h : ∀ j ∈ S, quadValue D u (P j) = 0) {v} (hv : v ∈ space P S) :
    quadValue D u v = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨j,hj,rfl⟩ := hv; exact h j hj
  | zero => simp [quadValue]
  | add _ _ _ _ h₁ h₂ => simp [quadValue,mul_add] at h₁ h₂ ⊢;rw [h₁,h₂,add_zero]
  | smul c _ _ he => simp [quadValue,constantCoeff_smul] at he ⊢;simp [he]

theorem distinct_slots {L : I → Parent K 6} {q : J K} (h : extra L q = 0)
    (a : I) (i j : Fin 6) (hne : i ≠ j) : quadValue q.val (L a i) (L a j) = 0 := by
  let S : PermExit1.Sub (Fin 6) 2 := ⟨{i,j},by simp [hne]⟩
  have he : slotMap (L a) q.val.val S.val = 0 := congrFun (congrFun h a) S
  rw [slotMap_apply] at he
  simp only [S,subprod,prod_insert (show i ∉ ({j} : Finset _) by simp [hne]),prod_singleton] at he
  exact he

def augmented (L : I → Parent K 6) (a : I) :
    J K →ₗ[K] (LinearMap.range (extra L) × (↥(essential (L a)) → K)) :=
  (extra L).rangeRestrict.prod (LinearMap.pi fun i => quadTest (by decide) (L a i) (L a i))

theorem vanish (L : I → Parent K 6) (a : I) (q : J K) (h : augmented L a q = 0)
    (u) (hu : u ∈ space (L a) univ) (v) (hv : v ∈ space (L a) univ) :
    quadTest (by decide) u v q = 0 := by
  have he : extra L q = 0 := congrArg Subtype.val (congrArg Prod.fst h)
  have hs (i j : Fin 6) : quadValue q.val (L a i) (L a j) = 0 := by
    by_cases hij : i = j
    · subst j
      by_cases hi : i ∈ essential (L a)
      · exact congrFun (congrArg Prod.snd h) ⟨i,hi⟩
      rw [mem_essential,not_not] at hi
      exact extend_right _ _ _ _ (fun j hj => distinct_slots he a i j
        (Ne.symm (mem_erase.mp hj).1)) hi
    exact distinct_slots he a i j hij
  change quadValue q.val u v = 0
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,_,rfl⟩ := hu
    exact extend_right _ _ _ _ (fun j _ => hs i j) hv
  | zero => simp [quadValue]
  | add _ _ _ _ h₁ h₂ => simp [quadValue,add_mul] at h₁ h₂ ⊢;rw [h₁,h₂,add_zero]
  | smul c _ _ he => simp [quadValue,constantCoeff_smul] at he ⊢;simp [he]

variable [CharZero K] {L : I → Parent K 6}

theorem pivot_budget (hd : delta L ≤ 7) (a : I) (v : ℕ) (hv : v ≤ 5)
    (hle : v ≤ finrank K (space (L a) univ)) :
    v*v ≤ 7 + (essential (L a)).card + 1 + v.choose 2 := by
  rw [← leadCard] at hle
  obtain ⟨P,hP,hv'⟩ := exists_subset_card_eq hle
  have h := test_bound (by decide : 2 ≤ 6) (augmented L a) _ (vanish L a) P hP (hv'.le.trans hv)
  have hr := (LinearMap.range (augmented L a)).finrank_le
  rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe] at hr
  change _ ≤ delta L + _ at hr
  rw [hv'] at h
  omega

theorem remove_two (hd : delta L ≤ 7) (a : I) :
    finrank K (space (L a) univ) ≤ 3 ∨
    ∃ i j : Fin 6, i ≠ j ∧ finrank K (space (L a) ((univ.erase i).erase j)) ≤ 2 := by
  have h : finrank K (space (L a) univ) ≤ 4 := by
    by_contra! he
    have h₅ := pivot_budget hd a 5 (by decide) he
    have hu := card_le_univ (essential (L a))
    rw [Fintype.card_fin] at hu
    rw [show Nat.choose 5 2 = 10 by decide] at h₅
    omega
  by_cases h₄ : finrank K (space (L a) univ) ≤ 3
  · exact .inl h₄
  have h₄' := pivot_budget hd a 4 (by decide) (by omega)
  rw [show Nat.choose 4 2 = 6 by decide] at h₄'
  obtain ⟨i,hi,j,hj,hij⟩ := (one_lt_card (s := essential (L a))).mp (by omega)
  rw [mem_essential] at hi hj
  have h₁ : space (L a) (univ.erase i) < space (L a) univ :=
    lt_of_le_not_ge (space_mono _ (erase_subset ..)) (fun hh => hi (hh (slot_mem _ (mem_univ i))))
  have h₂ : space (L a) ((univ.erase i).erase j) < space (L a) (univ.erase i) := by
    apply lt_of_le_not_ge (space_mono _ (erase_subset ..))
    intro hh
    have hsub : (univ.erase i).erase j ⊆ univ.erase j := by intro t ht; exact mem_erase.mpr ⟨(mem_erase.mp ht).1,mem_univ t⟩
    exact hj (space_mono (L a) hsub (hh (slot_mem _ (mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩))))
  have := Submodule.finrank_lt_finrank_of_lt h₁
  have := Submodule.finrank_lt_finrank_of_lt h₂
  exact .inr ⟨i,j,hij,by omega⟩

end Six
end PermAllN
