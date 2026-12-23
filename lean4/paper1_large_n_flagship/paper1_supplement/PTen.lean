import PTripleRank
import PermExit1.F4Full

/-! Identification of an actual cubic derivative with its triple coordinates,
for each ten-cell product in the interleaving example. -/
noncomputable section
namespace Paper1.Interleaved
open Finset Module MvPolynomial PermExit1 PermExit1.F4_0 LinearMap
universe u
variable {K : Type u} [Field K]
set_option maxHeartbeats 1100000

structure Ten where
  cells : Cells
  size : cells.card = 10
  bound : ∀ i ∈ cells, i < 100

namespace Ten
variable (a : Ten)
def slot : Fin 10 ≃ ↥a.cells :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,a.size])).symm
def num (t : Fin 10) := (a.slot t).val
def parent (K : Type u) [Field K] : Parent K 10 :=
  fun t => Pi.single (loc (a.num t)) 1

theorem num_inj : Function.Injective a.num := Subtype.val_injective.comp a.slot.injective
theorem covers : univ.image a.num = a.cells := by
  ext i
  constructor
  · rintro hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact (a.slot t).prop
  · intro hi
    exact mem_image.mpr ⟨a.slot.symm ⟨i,hi⟩,mem_univ _,by simp [num]⟩

theorem loc_inj : Function.Injective (fun t => loc (a.num t)) := by
  intro x y h
  have eq (t : Fin 10) : (finProdFinEquiv (loc (a.num t))).val = a.num t := by
    simp [loc,Fin.ofNat,Nat.mod_eq_of_lt (a.bound (a.num t) (a.slot t).prop)]
  exact a.num_inj ((eq x).symm.trans ((congrArg (fun i => (finProdFinEquiv i).val) h).trans (eq y)))

theorem independent (K : Type u) [Field K] : LinearIndependent K (a.parent K) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw t
  have e := congrFun hw (loc (a.num t))
  simpa [parent,Finset.sum_apply,Pi.single_apply,a.loc_inj.eq_iff] using e

theorem subproduct (K : Type u) [Field K] (s : Finset (Fin 10)) :
    (∏ t ∈ s, (linear K 10 (a.parent K t)).val) =
    ∏ i ∈ s.image a.num, (X (loc i) : Poly K 10) := by
  rw [prod_image a.num_inj.injOn]
  refine prod_congr rfl fun t _ => ?_
  simp [linear_apply,parent,Pi.single_apply]

theorem product (K : Type u) [Field K] :
    (term (a.parent K)).val = ∏ i ∈ a.cells, (X (loc i) : Poly K 10) := by
  rw [term_apply,a.subproduct,a.covers]

theorem read_triple (p : Op K 10 3) (s : Sub (Fin 10) 3) :
    phi (a.parent K) 3 (by decide) p s = p.val.coeff (word (s.val.image a.num)) := by
  rw [phi_eval,a.subproduct,monomial_read]
  intro i hi
  obtain ⟨t,_,rfl⟩ := mem_image.mp hi
  exact a.bound _ (a.slot t).prop

theorem zero_iff [CharZero K] (p : Op K 10 3) :
    act p.val (term (a.parent K)).val = 0 ↔
      ∀ s ∈ T a.cells, p.val.coeff (word s) = 0 := by
  rw [← mem_Ann (term (a.parent K)) (by decide) p,← read_ker,LinearMap.mem_ker,PermExit1.read,
    LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,inRad,
    Submodule.mem_comap,no_rad (a.independent K),Submodule.mem_bot]
  change phi (a.parent K) 3 (by decide) p = 0 ↔ _
  constructor
  · intro z S hS
    obtain ⟨hs,card⟩ := mem_powersetCard.mp hS
    rw [←a.covers] at hs
    obtain ⟨s,_,rfl⟩ := subset_image_iff.mp hs
    rw [← a.read_triple p ⟨s, (card_image_of_injective _ a.num_inj).symm.trans card⟩,z]
    rfl
  · intro h
    funext s
    rw [a.read_triple]
    exact h _ (mem_powersetCard.mpr ⟨by
      rw [← a.covers]; exact image_subset_image (subset_univ _),
      (card_image_of_injective _ a.num_inj).trans s.property⟩)

end Ten
end Paper1.Interleaved
