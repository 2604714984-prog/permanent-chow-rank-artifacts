module
public import PermAllN.Boolean
public import Mathlib.Data.Finset.NoncommProd

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

namespace Block
open Grid
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] {n : ℕ}
variable (H : I → SetN n)

omit [Fintype I] [DecidableEq I] in
theorem commute (K : Type*) [Field K] (i j : I) : Commute (U K (H i)) (U K (H j)) := by
  apply LinearMap.ext
  intro x
  simp only [mul_apply_eq_comp, U, ← sqMul_assoc]
  rw [sqMul_comm (vec K (H i))]

def prodU (K : Type*) [Field K] (a : I → ℕ) (s : Finset I) : Endo K (SetN n) :=
  s.noncommProd (fun i => U K (H i) ^ a i) fun i _ j _ _ =>
    ((commute H K i j).pow_right _).pow_left _

omit [Fintype I] in
theorem factor (K : Type*) [Field K] (a : I → ℕ) (s : Finset I) (i : I) (hi : i ∈ s) :
    prodU H K a s = U K (H i) ^ a i * prodU H K a (s.erase i) :=
  (s.mul_noncommProd_erase hi _ _).symm

theorem advance (K : Type*) [Field K] (a : I → ℕ) (i : I) :
    prodU H K (inc a i) univ = U K (H i) * prodU H K a univ := by
  have h : prodU H K (inc a i) (univ.erase i) = prodU H K a (univ.erase i) := by
    apply noncommProd_congr rfl
    intro j hj
    simp [inc, (mem_erase.mp hj).1]
  rw [factor H K _ _ i (mem_univ _), factor H K a _ i (mem_univ _), h,
    show inc a i i = a i + 1 by simp [inc], pow_succ', mul_assoc]

omit [DecidableEq I] in
theorem prod_zero (K : Type*) [Field K] : prodU H K 0 univ = 1 := by
  unfold prodU
  exact noncommProd_induction _ _ _ (fun x => x = 1)
    (by intro a b ha hb; rw [ha,hb,one_mul]) rfl (by simp)

omit [DecidableEq I] in
theorem comm_prod (K : Type*) [Field K] (a : I → ℕ) (i : I) :
    Commute (U K (H i)) (prodU H K a univ) :=
  noncommProd_commute _ _ _ _ fun j _ => (commute H K i j).pow_right _

omit [Fintype I] in
theorem degree (x : Sq K (Fin n)) (k : ℕ) (hx : ∀ S : SetN n, x S ≠ 0 → S.card = k)
    (a : I → ℕ) (s : Finset I) (S : SetN n) (h : prodU H K a s x S ≠ 0) :
    S.card = k + ∑ i ∈ s, a i := by
  have aux (A : SetN n) (y : Sq K (Fin n)) (d : ℕ)
      (hy : ∀ T : SetN n, y T ≠ 0 → T.card = d)
      (j : ℕ) (T : SetN n) (ht : (U K A^j) y T ≠ 0) : T.card = d+j := by
    induction j generalizing T with
    | zero => exact hy T ht
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, U_apply] at ht
      obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ht
      split at hi
      next hi' =>
        have := ih _ hi
        have := card_erase_add_one hi'
        omega
      contradiction
  induction s using Finset.induction_on generalizing S with
  | empty => simp [prodU] at h; simpa using hx S h
  | @insert i s hi ih =>
    rw [factor H K _ _ i (mem_insert_self ..), erase_insert hi, mul_apply_eq_comp] at h
    rw [sum_insert hi]
    have := aux (H i) _ _ ih (a i) S h
    omega

def Q (K : Type*) [Field K] : Sq K (Fin n) :=
  ∑ i, sqMul (vec K (H i)) (vec K (H i))

theorem recurrence (x : Sq K (Fin n)) (hx : sqMul (Q H K) x = 0) (a : I → ℕ) :
    ∑ i, prodU H K (inc (inc a i) i) univ x = 0 := by
  have he (i : I) : prodU H K (inc (inc a i) i) univ x =
      prodU H K a univ (sqMul (sqMul (vec K (H i)) (vec K (H i))) x) := by
    rw [advance, advance, ← mul_assoc, ((comm_prod H K a i).mul_left (comm_prod H K a i)).eq,
      mul_apply_eq_comp, mul_apply_eq_comp, sqMul_assoc]
    rfl
  simp_rw [he]
  rw [← map_sum]
  simp only [Q, map_sum, LinearMap.sum_apply] at hx
  rw [hx, map_zero]

end Block
end PermAllN
