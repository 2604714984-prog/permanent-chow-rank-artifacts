module

public import PermExit1P2.TallCount

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

def meets (d : ℕ) (U S : Flags n) := (inside d U).filter (fun A => ∃ i ∈ A.val, i ∈ S)

def view (K : Type u) [Field K] (S : Finset (Word n d)) : Layer K n d →ₗ[K] (S → K) where
  toFun f A := f A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def clean (V : Space K n d) (R : Flags n) := V ⊓ LinearMap.ker (view K (meets d univ R))

theorem cleanZero {V : Space K n d} {x : Layer K n d} (h : x ∈ clean V R)
    (A : Word n d) {i : Fin n} (hi : i ∈ R) (ha : i ∈ A.val) : x A = 0 := by
  have m : A ∈ meets d univ R := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,subset_univ _⟩,i,ha,hi⟩
  exact congrFun (LinearMap.mem_ker.mp h.2) ⟨A,m⟩

theorem touchCap (d : ℕ) (U S : Flags n) :
    (meets d U S).card ≤ S.card * (U.card-1).choose (d-1) := by
  let T := fun i => ((U.erase i).powersetCard (d-1)).image (insert i)
  have g : (meets d U S).image Subtype.val ⊆ (S ∩ U).biUnion T := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hu,i,hi,hs⟩ := mem_filter.mp hb
    have h := (mem_filter.mp hu).2
    refine mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨hs,h hi⟩,
      mem_image.mpr ⟨B.val.erase i,mem_powersetCard.mpr ⟨erase_subset_erase _ h,?_⟩,insert_erase hi⟩⟩
    rw [card_erase_of_mem hi,B.property]
  have a := (card_le_card g).trans card_biUnion_le
  rw [card_image_of_injective _ Subtype.val_injective] at a
  apply a.trans
  calc
    _ ≤ ∑ _i ∈ S ∩ U, (U.card-1).choose (d-1) := by
      apply sum_le_sum
      intro i hi
      exact card_image_le.trans_eq (by rw [card_powersetCard,card_erase_of_mem (mem_inter.mp hi).2])
    _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ (card_le_card inter_subset_left)

theorem trimLoss (V : Space K n d) (R : Flags n) :
    dim V-dim (clean V R) ≤ R.card*((n-1).choose (d-1):ℝ) := by
  let F := meets d univ R
  have h := touchCap d univ R
  rw [card_univ,Fintype.card_fin] at h
  have k : finrank K (V.map (view K F)) ≤ F.card :=
    (finrank_le _).trans_eq (by rw [finrank_pi,Fintype.card_coe])
  have g : dim (V.map (view K F)) ≤ R.card*((n-1).choose (d-1):ℝ) := by
    unfold dim;exact_mod_cast k.trans h
  unfold clean
  linarith only [rankOfMap (view K F) V,g]

theorem headCap (V : Space K n d) (U : Flags n) (ξ : Fin n → ℝ) (t : ℝ) (A : Flags n) :
    ((heads V U ξ t).card:ℝ) ≤ (avoidHeads V U ξ t A).card+A.card*((U.card-1).choose (d-1):ℝ) := by
  have g : heads V U ξ t ⊆ avoidHeads V U ξ t A ∪ meets d U A := by
    intro B hb
    by_cases z : Disjoint B.val A
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,z⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2.1.1⟩,
      not_disjoint_iff.mp z⟩)
  exact_mod_cast (card_le_card g).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (touchCap d U A) _))

theorem fullRank (V : Space K n d) : rank V univ = dim V := by
  let E := span K (col V '' (↑(univ : Finset (Word n d)) : Set (Word n d)))
  have z : E.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    exact (show x = 0 from Subtype.ext (funext fun A =>
      (mem_dualCoannihilator x).mp hx (col V A) (subset_span ⟨A,mem_univ _,rfl⟩)))
  have f := Subspace.finrank_add_finrank_dualCoannihilator_eq E
  rw [z,finrank_bot,add_zero] at f
  exact congrArg Nat.cast f

theorem subRank (V : Space K n d) (S T : Finset (Word n d)) (h : univ ⊆ S ∪ T) :
    dim V ≤ rank V S + T.card := by
  have a : rank V T ≤ T.card := by
    unfold rank dim
    rw [Set.image_eq_range]
    exact_mod_cast (finrank_range_le_card (R:=K) (fun A : T => col V A)).trans_eq (Fintype.card_coe _)
  rw [← fullRank V,show univ = S ∪ T from Subset.antisymm h (subset_univ _)]
  apply le_trans _ (add_le_add le_rfl a)
  unfold rank dim
  rw [coe_union,Set.image_union,Submodule.span_union]
  exact_mod_cast Nat.le.intro (Submodule.finrank_sup_add_finrank_inf_eq _ _)

theorem floorWeight (ξ : Fin n → ℝ) {x : ℝ} (h : ∀ i ∈ U, x ≤ ξ i) (B : Word n d)
    (hb : B.val ⊆ U) : d*x ≤ wt ξ B := by
  have a : ∑ _i ∈ B.val, x ≤ wt ξ B := sum_le_sum fun i hi => h i (hb hi)
  rwa [sum_const,nsmul_eq_mul,B.property] at a
