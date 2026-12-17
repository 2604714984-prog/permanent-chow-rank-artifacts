module

public import PermExit1P1.Reversal

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


variable {N d : ℕ}

def reflectAt (i : Fin N) : Op N :=
  diagonal fun X => if i ∈ X then -1 else 1

theorem composeRaise (a b : Board N) :
    raiseSet a * raiseSet b = if Disjoint a b then raiseSet (a ∪ b) else 0 := by
  ext X Y
  rw [Matrix.mul_apply,sum_eq_single (X \ a)]
  · rw [raiseSet,of_apply,raiseSet,of_apply]
    have e : a ⊆ X ∧ b ⊆ X \ a ∧ (X \ a) \ b = Y ↔
        Disjoint a b ∧ a ∪ b ⊆ X ∧ X \ (a ∪ b) = Y := by
      simp only [disjoint_left, Finset.subset_iff, Finset.ext_iff, mem_sdiff, mem_union, ← forall_and]
      exact forall_congr' fun _ => by tauto
    split_ifs with h1 h2 h3 <;> simp only [raiseSet,of_apply,Matrix.zero_apply] <;>
      (try split_ifs) <;> simp only [mul_zero,zero_mul,one_mul] <;> tauto
  · intro Z _ hz
    simp [raiseSet, Ne.symm hz]
  · simp

theorem commuteRaise (a b : Board N) : raiseSet a * raiseSet b = raiseSet b * raiseSet a := by
  simp only [composeRaise,disjoint_comm,union_comm]

theorem separateCommute {a b : Board N} (h : Disjoint a b) :
    raiseSet a * (raiseSet b)ᴴ = (raiseSet b)ᴴ * raiseSet a := by
  rw [orderedPair]
  simp [disjoint_iff_inter_eq_empty.mp h]

theorem siteComm (i : Fin N) :
    (raiseSet {i})ᴴ * raiseSet {i} - raiseSet {i} * (raiseSet {i})ᴴ = reflectAt i := by
  ext X Y
  rw [Matrix.sub_apply,factorBackward,factorForward,reflectAt,diagonal_apply]
  have he : raiseSet (∅ : Board N) = 1 := by
    ext A B
    simp [raiseSet,Matrix.one_apply]
  have hx : exchange ({i} : Board N) {i} = 1 := by
    rw [exchange,sdiff_self,show (⊥ : Board N) = ∅ by rfl,he,conjTranspose_one,mul_one]
  rw [hx]
  simp only [Matrix.one_apply,inter_self,prod_singleton,occ]
  split_ifs <;> norm_num

theorem commutatorWord (a b : Board N) (i : Fin N) :
    ((raiseSet b)ᴴ * raiseSet a) * raiseSet {i} - raiseSet {i} * ((raiseSet b)ᴴ * raiseSet a) =
      if i ∈ b then reflectAt i * (raiseSet (b.erase i))ᴴ * raiseSet a else 0 := by
  rw [Matrix.mul_assoc,commuteRaise a,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.sub_mul]
  by_cases h : i ∈ b
  · have e : raiseSet b = raiseSet (b.erase i) * raiseSet {i} := by
      rw [composeRaise,ite_eq_left (by simp),union_comm,singleton_union,insert_erase h]
    rw [ite_eq_left h,e,conjTranspose_mul,Matrix.mul_assoc,
      ← separateCommute (by simp : Disjoint {i} (b.erase i)),
      ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.sub_mul,siteComm]
  · rw [ite_eq_right h,separateCommute (by simpa using h : Disjoint {i} b),sub_self,zero_mul]

theorem reflectEnergy (i : Fin N) (x : Board N → ℂ) :
    energy (reflectAt i *ᵥ x) = energy x := by
  unfold energy
  refine sum_congr rfl fun X _ => ?_
  simp [reflectAt,mulVec,dotProduct,diagonal_apply]
  split <;> simp

theorem sumImageLe (f : Board N → Board N) (s : Finset (Board N)) (x : Board N → ℂ)
    (h : ∀ X ∈ s, ∀ Y ∈ s, f X = f Y → X = Y) :
    ∑ X ∈ s, ‖x (f X)‖^2 ≤ ∑ Y, ‖x Y‖^2 := by
  rw [← sum_image (f := fun Y => ‖x Y‖^2) (show Set.InjOn f s from
    fun X hx Y hy he => h X hx Y hy he)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem raiseEnergy (a : Board N) (x : Board N → ℂ) :
    energy (raiseSet a *ᵥ x) ≤ energy x := by
  have e (X : Board N) : (raiseSet a *ᵥ x) X = if a ⊆ X then x (X \ a) else 0 := by
    by_cases h : a ⊆ X <;> simp [mulVec,dotProduct,raiseSet,h]
  unfold energy
  simp only [e,apply_ite (fun z : ℂ => ‖z‖),norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0)]
  rw [← sum_filter]
  refine sumImageLe (fun X => X \ a) _ x ?_
  · intro X hx Y hy he
    rw [← union_sdiff_of_subset (mem_filter.mp hx).2,he,union_sdiff_of_subset (mem_filter.mp hy).2]

theorem deleteEnergy (a : Board N) (x : Board N → ℂ) :
    energy ((raiseSet a)ᴴ *ᵥ x) ≤ energy x := by
  have e (X : Board N) : ((raiseSet a)ᴴ *ᵥ x) X = if Disjoint a X then x (a ∪ X) else 0 := by
    by_cases h : Disjoint a X <;> simp [mulVec,dotProduct,conjTranspose_apply,raisingAlt,h]
  unfold energy
  simp only [e,apply_ite (fun z : ℂ => ‖z‖),norm_zero,ite_pow,zero_pow (by decide : 2 ≠ 0)]
  rw [← sum_filter]
  refine sumImageLe (fun X => a ∪ X) _ x ?_
  · intro X hx Y hy he
    rw [← union_sdiff_cancel_left (mem_filter.mp hx).2,he,
      union_sdiff_cancel_left (mem_filter.mp hy).2]

end Perm86.P1
