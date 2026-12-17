module

public import PermExit1.MergeMark
public import PermExit1P3

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge.W
open PermExit1 F4_0 Finset Module LinearMap PermExit1P3
open scoped Classical
universe u v
variable {K : Type u} [Field K] [CharZero K] {n j : ℕ} {ι : Type v} [Fintype ι]
  (L : ι → Parent K n) (h : 2 ≤ n)


def weightedTerm (P : Parent K n) : Poly K n := (term P).val

def ranks (E : Finset ι) (j : ℕ) : Submodule K (Poly K n) :=
  if hj : j ≤ n then (Z L E j hj).map (MvPolynomial.homogeneousSubmodule (Cell n) K j).subtype else ⊥
def boardAt (K : Type u) [Field K] (n j : ℕ) : Submodule K (Poly K n) :=
  if hj : j ≤ n then (Pspace K n j hj).map (MvPolynomial.homogeneousSubmodule (Cell n) K j).subtype else ⊥

omit [CharZero K] in
theorem boardFinite (K : Type u) [Field K] (n j : ℕ) : Module.Finite K (boardAt K n j) := by
  unfold boardAt
  by_cases hj : j ≤ n
  · rw [dite_eq_left hj]; infer_instance
  · rw [dite_eq_right hj]; infer_instance

theorem boardDim (K : Type u) [Field K] [CharZero K] (n j : ℕ) (hj : j ≤ n) :
    (finrank K (boardAt K n j):ℝ) = (layer n j)^2 := by
  rw [boardAt,dite_eq_left hj,← ((Pspace K n j hj).equivMapOfInjective _ (Submodule.injective_subtype _)).finrank_eq]
  have t : finrank K (Pspace K n j hj) = (n.choose j)^2 := by
    unfold Pspace
    rw [← (polarPair K n j).finrank_map_eq,polar_single,Ann,← LinearMap.range_dualMap_eq_dualAnnihilator_ker,
      LinearMap.finrank_range_dualMap_eq_finrank_range]
    exact (board_basis K n j hj).2
  rw [t,layer,Nat.cast_pow]

def ledger (M : Finset ι) : Book n M where
  H i := Htrue (L i) (n/2) (by omega)
  c E j := if hj : j ≤ n then contactRank L h E j hj else 0
  k E j := if hj : j ≤ n then kRank L h E j hj else 0
  height i _ := by
    have t := (widthBoundH (L i) h (n/2) (by omega)).1.trans
      ((Submodule.finrank_le _).trans_eq (layer_finrank K n (n/2)))
    exact ⟨by positivity,by unfold center; exact_mod_cast t⟩
  contact E _ j hj := by
    rw [dite_eq_left hj]
    have t := (Nat.le_add_left _ _).trans_eq (balanceRanks L h E j hj).2
    exact ⟨by positivity, by unfold layer;exact_mod_cast t⟩
  mono E F sub _ j hj := by
    rw [dite_eq_left hj,dite_eq_left hj]
    apply Nat.cast_le.mpr
    let a := PermExit1P3C.ordinary K n ι L h
    exact (k_eq a E j hj).le.trans (((PermExit1P3C.ranks_mono a sub j hj).2.1).trans_eq
      (k_eq a F j hj).symm)
  contactDelete E _ i j ij hj := by
    have hi := ij.trans hj
    rw [dite_eq_left hj,dite_eq_left hi]
    let a := PermExit1P3C.ordinary K n ι L h
    rw [show contactRank L h E j hj = _ from c_eq a E j hj,
        show contactRank L h E i hi = _ from c_eq a E i hi]
    exact (slots L h).cRank_descent a E ij hj (fun _ _ k => k.trans hj)
      PermExit1P3C.ordinary_contact

variable {M : Finset ι}
theorem cost (E : Finset ι) (hj : j ≤ n) :
    (ledger L h M).c E j = contactRank L h E j hj := dite_eq_left hj
theorem priced (E : Finset ι) (hj : j ≤ n) :
    (ledger L h M).k E j = kRank L h E j hj := dite_eq_left hj
theorem zVal (E : Finset ι) (hj : j ≤ n) :
    (ledger L h M).z E j = zRank L h E j hj := by
  rw [Book.z,cost L h E hj,priced L h E hj,← Nat.cast_add,(balanceRanks ..).1]

theorem boardContact (M E : Finset ι) (hj : j ≤ n) :
    (finrank K (boardAt K n j ⊓ ranks L E j : Submodule K (Poly K n)):ℝ) = (ledger L h M).c E j := by
  rw [cost L h E hj,ranks,boardAt,dite_eq_left hj,dite_eq_left hj,inf_comm,
    ← Submodule.map_inf _ (Submodule.injective_subtype _),← ((Z L E j hj ⊓ Pspace K n j hj : Submodule K (Hom K n j)).equivMapOfInjective _ (Submodule.injective_subtype _)).finrank_eq,← (polarPair K n j).finrank_map_eq,
    Submodule.map_inf _ (polarPair K n j).injective]
  unfold Z Pspace contactRank contact
  rw [(polarIdentification L E j hj).1,(polarIdentification L E j hj).2,
    range_dualMap_eq_dualAnnihilator_ker,ordinary_ker,range_dualMap_eq_dualAnnihilator_ker]
  rfl

def reads : Reads ι n where
  width i := width (L i) (by omega)
  full i := FullAt (L i) h
  fullWidth i hi := (slots L h).FullAt_width i hi
  phi i j := finrank K (imageAt (L i) j)
  v E i := vInc L h E i (primary n) (by unfold primary endW; simp;omega)
  shrink E F sub i _ := by
    apply Submodule.finrank_mono
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨x.val,?_⟩,rfl⟩
    exact (mem_readings_ker ..).mpr fun k hk => (mem_readings_ker ..).mp x.2 k (sub hk)

end Perm86.Merge.W
