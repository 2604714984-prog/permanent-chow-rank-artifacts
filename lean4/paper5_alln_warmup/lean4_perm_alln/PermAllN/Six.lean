module
public import PermAllN.ProductsSpan

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

namespace Six
variable {K I : Type*} [Field K] [CharZero K] {L : I → Parent K 6}

theorem cubic_cap (hd : delta L ≤ 7) (a : I) :
    finrank K (B (L a) univ 3) ≤ 12 := by
  rcases remove_two hd a with h | ⟨i,j,_,h⟩
  · exact (power_bound _ _ _).trans ((Nat.choose_le_choose 3
      (show finrank K (space (L a) univ) + 3 - 1 ≤ 5 by omega)).trans (by decide))
  let T := (univ.erase i).erase j
  have aux (d) : finrank K (B (L a) T d) ≤ (2+d-1).choose d :=
    (power_bound _ _ _).trans (Nat.choose_le_choose _ (by dsimp [T]; omega))
  have h₁ : finrank K (B (L a) T 1) ≤ 2 := aux 1
  have h₂ : finrank K (B (L a) T 2) ≤ 3 := aux 2
  have h₃ : finrank K (B (L a) T 3) ≤ 4 := aux 3
  exact (erase_bound (L a) univ 2 i).trans (Nat.add_le_add
    ((erase_bound _ _ 2 j).trans (Nat.add_le_add h₃ h₂))
    ((erase_bound _ _ 1 j).trans (Nat.add_le_add h₂ h₁)))

omit [CharZero K] in
theorem coeval_mem (P : Parent K 6) (c : K) (D : Op K 6 3) :
    coeval c P (slotMap P D.val) ∈ B P univ 3 := by
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro S _
  by_cases h : S.card = 3
  · exact Submodule.smul_mem _ _ (memB _ (subset_univ _) (by simp [card_compl,h]))
  rw [slotMap_support P D _ h,zero_smul]
  exact Submodule.zero_mem _

variable [Fintype I] {w : I → K}

def combine (L : I → Parent K 6) :
    (∀ a, ↥(B (L a) univ 3)) →ₗ[K] Poly K 6 where
  toFun x := ∑ a, (x a).val
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [smul_sum]

theorem cubic_demand (h : TrueTable w L) :
    400 ≤ ∑ a, finrank K (B (L a) univ 3) := by
  have hi : LinearMap.range (Board.polar K 6 3) ≤ LinearMap.range (combine L) := by
    rintro _ ⟨D,rfl⟩
    refine ⟨fun a => ⟨_,coeval_mem (L a) (w a) D⟩,?_⟩
    change ∑ a, coeval (w a) (L a) (slotMap (L a) D.val) = act D.val (target K 6).val
    rw [← show PermExit1.eval w L = target K 6 from h]
    simp only [PermExit1.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,evaluation]
  have hh := (Submodule.finrank_mono hi).trans (combine L).finrank_range_le
  rw [Module.finrank_pi_fintype] at hh
  change rk (Board.polar K 6 3) ≤ _ at hh
  rw [polar_rank] at hh
  exact hh

theorem reduced (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ a i, L a i ≠ 0) :
    32 ≤ Fintype.card I := by
  have lo : 31 ≤ Fintype.card I := Dn_6 ▸ reduced_bound (by decide) h hl
  by_contra! short
  have he : Fintype.card I = 31 := by omega
  have hd := delta_le h hw hl he.le
  have hh := (cubic_demand h).trans (sum_le_sum (s := univ) fun a _ => cubic_cap hd a)
  rw [sum_const,card_univ,he] at hh
  exact (by decide : ¬400 ≤ (31:ℕ) • (12:ℕ)) hh

theorem lower {m : ℕ} (T : Table K 6 m) (h : TrueTable T.w T.L) : 32 ≤ m := by
  obtain ⟨s,hs,he⟩ := delete_zero T.w T.L
  have ht : TrueTable (fun a : s => T.w a) (fun a : s => T.L a) := he.trans h
  have hh := reduced ht (fun a => ((hs a).mp a.property).1)
    (fun a => ((hs a).mp a.property).2)
  rw [Fintype.card_coe] at hh
  exact hh.trans ((card_le_univ _).trans_eq (Fintype.card_fin m))

end Six

theorem Perm6_RankEq (K : Type*) [Field K] [CharZero K] : RankEq K 6 :=
  ⟨glynn_upper K 6 (by decide),fun _ T h => Six.lower T h⟩

end PermAllN
