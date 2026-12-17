module

public import PermR90P5Border.GraphOrder

/-! Nilpotence in the unsaturated graph algebra over any local Bézout domain. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Order
open IsLocalRing Finset Module

variable {R : Type*} [CommRing R] [IsLocalRing R] {ι α : Type*}
    [Fintype ι] (X : α → ι → R)

theorem nil_gen (hv : ∀ a i, residue R (X a i) = 0) (a : α) :
    red X (gen X a) ^ Fintype.card ι = 0 := by
  have eq : ∏ i : ι, (gen X a - algebraMap R _ (X a i)) = 0 := by
    apply Subtype.ext
    funext j
    change atPoint X j (∏ i : ι, (gen X a - algebraMap R _ (X a i))) = 0
    rw [map_prod]
    apply prod_eq_zero (mem_univ j)
    rw [map_sub,at_gen,at_ground,sub_self]
  simpa only [map_prod,map_sub,red_ground,hv,map_zero,sub_zero,prod_const,card_univ] using
    congrArg (red X) eq

theorem rad_nilradical (hv : ∀ a i, residue R (X a i) = 0) :
    rad X ≤ nilradical (Fiber X) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact mem_nilradical.mpr ⟨_,nil_gen X hv a⟩

theorem nil_rad [IsDomain R] [IsBezout R] [Finite α]
    (sep : Separated X) (hv : ∀ a i, residue R (X a i) = 0) :
    rad X ^ Fintype.card ι = ⊥ := by
  have := IsNoetherianRing.of_finite (ResidueField R) (Fiber X)
  have h := Five.nil_chain (ResidueField R) (rad X)
    ((rad_nilradical X hv).trans (nilradical_le_jacobson _)) (Fintype.card ι) ⊤
    ((Submodule.finrank_le _).trans (fiber_rank X sep).le)
  simpa using h

end PermR90P5Border.Bridge.Order
