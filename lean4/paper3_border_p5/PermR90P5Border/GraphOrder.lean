module

public import PermR90P5Border.GraphLift
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Flat.TorsionFree

/-! The unsaturated algebra of graph coordinates over a general valuation ring.
The special fiber is the quotient by the extended maximal ideal. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Module IsLocalRing Finset

namespace Order
variable {R : Type*} [CommRing R] {ι α : Type*} (X : α → ι → R)

def generated := Algebra.adjoin R (Set.range X)

def gen (a : α) : generated X := ⟨X a, Algebra.subset_adjoin (Set.mem_range_self a)⟩

variable [Fintype ι]

instance finite [Finite α] : Module.Finite R (generated X) :=
  Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range X)
    (fun x _ => IsIntegral.of_finite R x)

instance free [Finite α] [IsDomain R] [IsLocalRing R] [IsBezout R] :
    Module.Free R (generated X) := by
  have h : Module.Flat R (generated X) :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  exact Module.free_of_flat_of_isLocalRing

def atPoint (i : ι) : generated X →+* R :=
  (Pi.evalRingHom _ i).comp (generated X).val.toRingHom

omit [Fintype ι] in
theorem at_gen (i : ι) (a : α) : atPoint X i (gen X a) = X a i := rfl

omit [Fintype ι] in
theorem at_ground (i : ι) (r : R) : atPoint X i (algebraMap R (generated X) r) = r := rfl

def Separated : Prop := ∀ i j : ι, i ≠ j → ∃ a, X a i ≠ X a j

theorem indicator [IsDomain R] (sep : Separated X) (i : ι) :
    ∃ y : generated X, atPoint X i y ≠ 0 ∧ ∀ j ≠ i, atPoint X j y = 0 := by
  classical
  have ex (j : ι) : ∃ y : generated X,
      atPoint X i y ≠ 0 ∧ (j ≠ i → atPoint X j y = 0) := by
    by_cases h : j = i
    · exact ⟨1,by simp,by simp [h]⟩
    obtain ⟨a,ha⟩ := sep i j (Ne.symm h)
    exact ⟨gen X a - algebraMap R _ (X a j), by rw [map_sub,at_gen,at_ground]; exact sub_ne_zero.mpr ha,
      fun _ => by rw [map_sub,at_gen,at_ground,sub_self]⟩
  choose y hy hz using ex
  refine ⟨∏ j, y j, ?_, fun j hj => ?_⟩
  · rw [map_prod]; exact prod_ne_zero_iff.mpr fun j _ => hy j
  · rw [map_prod]; exact prod_eq_zero (mem_univ j) (hz j hj)

theorem rank_eq [Finite α] [IsDomain R] [IsLocalRing R] [IsBezout R] (sep : Separated X) :
    finrank R (generated X) = Fintype.card ι := by
  classical
  apply le_antisymm
  · rw [← finrank_pi R]
    exact LinearMap.finrank_le_finrank_of_injective (f := (generated X).val.toLinearMap)
      Subtype.val_injective
  choose y hy hz using indicator X sep
  have hi : LinearIndependent R y := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have hh := congrArg (atPoint X i) hg
    simp only [map_sum, Algebra.smul_def, map_mul, at_ground, map_zero] at hh
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by rw [hz j i hj.symm,mul_zero])] at hh
    exact (mul_eq_zero.mp hh).resolve_right (hy i)
  exact hi.fintype_card_le_finrank

variable [IsLocalRing R]

abbrev fiberIdeal := Ideal.map (algebraMap R (generated X)) (maximalIdeal R)
def Fiber := (generated X) ⧸ fiberIdeal X
deriving CommRing

instance algebra : Algebra (ResidueField R) (Fiber X) :=
  inferInstanceAs (Algebra (R ⧸ maximalIdeal R) ((generated X) ⧸ fiberIdeal X))

def red : generated X →+* Fiber X := Ideal.Quotient.mk _

def rad : Ideal (Fiber X) := Ideal.span (Set.range (fun a => red X (gen X a)))

omit [Fintype ι] in
theorem red_ground (x : R) :
    red X (algebraMap R _ x) = algebraMap (ResidueField R) (Fiber X) (residue R x) := rfl

omit [Fintype ι] in
theorem red_surjective : Function.Surjective (red X) := Ideal.Quotient.mk_surjective

variable [IsDomain R] [IsBezout R] [Finite α]

instance fiberFinite : Module.Finite (ResidueField R) (Fiber X) :=
  Module.Finite.of_surjective
    ((basisQuotient (Module.Free.chooseBasis R (generated X))).equivFun.symm.toLinearMap)
    (LinearEquiv.surjective _)

theorem fiber_rank (sep : Separated X) : finrank (ResidueField R) (Fiber X) = Fintype.card ι := by
  exact (finrank_quotient_map (R := R) (S := generated X)).trans (rank_eq X sep)

def integralBasis (sep : Separated X) : Basis ι R (generated X) :=
  (Module.Free.chooseBasis R (generated X)).reindex (Fintype.equivOfCardEq
    ((finrank_eq_card_chooseBasisIndex R (generated X)).symm.trans (rank_eq X sep)))

def fiberBasis (sep : Separated X) : Basis ι (ResidueField R) (Fiber X) :=
  basisQuotient (integralBasis X sep)

theorem fiberBasis_apply (sep : Separated X) (i : ι) :
    fiberBasis X sep i = red X (integralBasis X sep i) :=
  basisQuotient_apply _ i

omit [Fintype ι] [IsDomain R] [IsBezout R] [IsLocalRing R] [Finite α] in
theorem gen_induction {p : generated X → Prop}
    (hg : ∀ a, p (gen X a)) (hc : ∀ r, p (algebraMap R _ r))
    (ha : ∀ x y, p x → p y → p (x+y)) (hm : ∀ x y, p x → p y → p (x*y)) :
    ∀ x, p x := by
  rintro ⟨x,hx⟩
  exact Algebra.adjoin_induction (p := fun y hy => p ⟨y,hy⟩)
    (by rintro _ ⟨a,rfl⟩; exact hg a) hc
    (fun x y hx hy => ha ⟨x,hx⟩ ⟨y,hy⟩) (fun x y hx hy => hm ⟨x,hx⟩ ⟨y,hy⟩) hx

omit [Fintype ι] [IsDomain R] [IsBezout R] [Finite α] in
theorem fiber_gen :
    Algebra.adjoin (ResidueField R) (Set.range (fun a => red X (gen X a))) = ⊤ := by
  refine top_unique (fun x _ => ?_)
  obtain ⟨y,rfl⟩ := red_surjective X x
  apply gen_induction X (p := fun z => red X z ∈ Algebra.adjoin (ResidueField R)
      (Set.range (fun a => red X (gen X a)))) _ _ _ _ y
  · exact fun a => Algebra.subset_adjoin ⟨a,rfl⟩
  · exact fun r => (Algebra.adjoin _ _).algebraMap_mem (residue R r)
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x y hx hy
    rw [map_mul]
    exact mul_mem hx hy

end Order
end PermR90P5Border.Bridge

