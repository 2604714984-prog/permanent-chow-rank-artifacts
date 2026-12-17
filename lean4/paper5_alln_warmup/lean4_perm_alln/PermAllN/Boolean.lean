module
public import PermAllN.Grid

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

namespace Block
variable {K : Type*} [Field K] {n : ℕ}
abbrev SetN (n : ℕ) := Finset (Fin n)

def vec (K : Type*) [Field K] (H : SetN n) : Sq K (Fin n) :=
  ∑ i ∈ H, unit K {i}

def U (K : Type*) [Field K] (H : SetN n) : Endo K (SetN n) := sqMul (vec K H)

def D (K : Type*) [Field K] (H : SetN n) : Endo K (SetN n) where
  toFun x S := ∑ i ∈ H, if i ∈ S then 0 else x (insert i S)
  map_add' := by
    intros; funext
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  map_smul' := by intros; funext; simp [mul_ite, mul_sum]

theorem U_apply (H : SetN n) (x : Sq K (Fin n)) (S : SetN n) :
    U K H x S = ∑ i ∈ H, if i ∈ S then x (S.erase i) else 0 := by
  simp [U, vec, map_sum, LinearMap.sum_apply, sqMul_unit_apply,
    sdiff_singleton_eq_erase]

theorem D_apply (H : SetN n) (x : Sq K (Fin n)) (S : SetN n) :
    D K H x S = ∑ i ∈ H, if i ∈ S then 0 else x (insert i S) := rfl

def weight (H S : SetN n) : ℤ := 2*((H ∩ S).card:ℤ) - H.card

theorem cross (x : Sq K (Fin n)) (S : SetN n) (i j : Fin n) :
    (if i ∈ S then (if j ∈ S.erase i then 0 else x (insert j (S.erase i))) else 0) =
    (if j ∈ S then 0 else if i ∈ insert j S then x ((insert j S).erase i) else 0) +
      if i = j then (if i ∈ S then x S else -x S) else 0 := by
  by_cases he : i = j
  · subst i
    by_cases h : j ∈ S <;> simp [h]
  · simp [he, Ne.symm he, erase_insert_of_ne (Ne.symm he)]
    split_ifs <;> rfl

theorem ladder (H : SetN n) : Ladder (U K H) (D K H) (weight H) := by
  constructor
  · intro x S
    simp only [U_apply, D_apply]
    have h (i : Fin n) : (if i ∈ S then ∑ j ∈ H,
        (if j ∈ S.erase i then (0:K) else x (insert j (S.erase i))) else 0) =
        ∑ j ∈ H, (if i ∈ S then (if j ∈ S.erase i then 0 else x (insert j (S.erase i))) else 0) := by
      by_cases hi : i ∈ S <;> simp [hi]
    simp_rw [h, cross x S]
    rw [sum_comm]
    simp only [sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [hi]
    · have he : (∑ j ∈ H, ∑ i ∈ H, if i = j then
          (if i ∈ S then x S else -x S) else 0) =
          ∑ j ∈ H, ((if j ∈ S then 2*x S else 0) - x S) := by
        refine sum_congr rfl fun j hj => ?_
        by_cases h : j ∈ S <;> simp [hj,h,two_mul]
      rw [he, sum_sub_distrib, ← sum_filter, show H.filter (· ∈ S) = H ∩ S by ext; simp]
      simp [weight]; ring
  · intro x S
    rw [U_apply, U_apply, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    by_cases h : i ∈ S
    · have he : H ∩ S.erase i = (H ∩ S).erase i := by ext; simp; tauto
      have hc := card_erase_add_one (mem_inter.mpr ⟨hi,h⟩)
      have hw : weight H (S.erase i) = weight H S - 2 := by unfold weight; rw [he]; omega
      simp [h,hw]
    · simp [h]

theorem nil (H : SetN n) (x : Sq K (Fin n)) (j : ℕ) (hj : n < j) :
    (U K H ^ j) x = 0 := by
  suffices key : ∀ d : ℕ, ∀ S : SetN n, S.card < d → (U K H ^ d) x S = 0 by
    exact funext fun S => key j S ((card_finset_fin_le S).trans_lt hj)
  intro d
  induction d with
  | zero => intros; omega
  | succ d ih =>
    intro S h
    rw [pow_succ', mul_apply_eq_comp, U_apply]
    refine sum_eq_zero fun i _ => ?_
    split
    next hi => exact ih _ (by have := card_erase_add_one hi; omega)
    rfl

end Block
end PermAllN
