module

public import PermExit1.Target

/-!
The full apolar ideal of the permanent. A repeated row or column is zero in the
quadratic quotient. A single exchange can bring any prescribed occupied row and
column together, so induction identifies all monomials with equal margins.
-/
@[expose] public section
noncomputable section
namespace PermExit1

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

/-- The ungraded annihilator, with ideal closure furnished by composition of actions. -/
def annihilatorIdeal (p : Poly K n) : Ideal (Poly K n) where
  carrier := {a | act a p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change act a p = 0 at ha
    change act b p = 0 at hb
    simp [ha, hb]
  smul_mem' := by
    intro a b hb
    change act b p = 0 at hb
    change act (a * b) p = 0
    rw [act_mul, hb, map_zero]

theorem mem_annihilatorIdeal (p a : Poly K n) : a ∈ annihilatorIdeal p ↔ act a p = 0 :=
  Iff.rfl

namespace Board

def quadIdeal (K : Type*) [Field K] (n : ℕ) : Ideal (Poly K n) :=
  Ideal.span ((opSpace K n 2).subtype '' (axisSq K n ∪ rectDiff K n))

def residue (K : Type*) [Field K] (α : Idx n) :=
  Ideal.Quotient.mk (quadIdeal K n) (monomial α 1)

def cellClass (K : Type*) [Field K] (i j : Fin n) :=
  Ideal.Quotient.mk (quadIdeal K n) (X (i, j))

theorem residue_step (K : Type*) [Field K] (i j : Fin n) (α : Idx n) :
    residue K (Finsupp.single (i,j) 1 + α) = cellClass K i j * residue K α := by
  rw [residue, monomial_single_add, pow_one, map_mul]
  rfl

theorem axis_zero (K : Type*) [Field K] (i j k l : Fin n)
    (h : i = k ∨ j = l) : cellClass K i j * cellClass K k l = 0 := by
  rw [cellClass, cellClass, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨cellPair K (i, j) (k, l), Or.inl ⟨_, _, h, rfl⟩, rfl⟩

theorem exchange (K : Type*) [Field K] (i j k l : Fin n) :
    cellClass K i j * cellClass K k l = cellClass K i l * cellClass K k j := by
  by_cases hi : i = k
  · subst k; exact mul_comm _ _
  by_cases hj : j = l
  · subst l; rfl
  simp only [cellClass, ← map_mul, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨cellPair K (i,j) (k,l) - cellPair K (i,l) (k,j),
    Or.inr ⟨i, k, j, l, hi, hj, rfl⟩, rfl⟩

theorem split_row (α : Idx n) (i : Fin n) (h : rows α i ≠ 0) :
    ∃ j : Fin n, ∃ γ : Idx n, α = Finsupp.single (i, j) 1 + γ := by
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero (f := fun j => α (i,j)) h
  have ht : Finsupp.single (i,j) 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
  exact ⟨j, _, (add_tsub_cancel_of_le ht).symm⟩

theorem split_col (α : Idx n) (j : Fin n) (h : cols α j ≠ 0) :
    ∃ i : Fin n, ∃ γ : Idx n, α = Finsupp.single (i, j) 1 + γ := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (f := fun i => α (i,j)) h
  have ht : Finsupp.single (i,j) 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  exact ⟨i, _, (add_tsub_cancel_of_le ht).symm⟩

theorem residue_bad (K : Type*) [Field K] (α : Idx n) (h : ¬ Good α) :
    residue K α = 0 := by
  unfold Good at h
  rw [not_and_or] at h
  rcases h with h | h
  · obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨j, γ, rfl⟩ := split_row α i (by omega)
    simp only [rows_add, rows_single, ↓reduceIte] at hi
    obtain ⟨l, δ, rfl⟩ := split_row γ i (by omega)
    rw [residue_step, residue_step, ← mul_assoc, axis_zero _ _ _ _ _ (Or.inl rfl), zero_mul]
  · obtain ⟨j, hj⟩ := not_forall.mp h
    obtain ⟨i, γ, rfl⟩ := split_col α j (by omega)
    simp only [cols_add, cols_single, ↓reduceIte] at hj
    obtain ⟨k, δ, rfl⟩ := split_col γ j (by omega)
    rw [residue_step, residue_step, ← mul_assoc, axis_zero _ _ _ _ _ (Or.inr rfl), zero_mul]

theorem align (K : Type*) [Field K] (α : Idx n) (i j : Fin n)
    (hr : rows α i ≠ 0) (hc : cols α j ≠ 0) :
    ∃ γ : Idx n, rows α = rows (Finsupp.single (i, j) 1 + γ) ∧
      cols α = cols (Finsupp.single (i, j) 1 + γ) ∧
      residue K α = cellClass K i j * residue K γ := by
  obtain ⟨l, δ, rfl⟩ := split_row α i hr
  by_cases hj : l = j
  · subst l
    exact ⟨δ, rfl, rfl, residue_step ..⟩
  simp only [cols_add, cols_single, ite_eq_right hj, zero_add] at hc
  obtain ⟨k, γ, rfl⟩ := split_col δ j hc
  refine ⟨Finsupp.single (k, l) 1 + γ, ?_, ?_, ?_⟩
  · funext t; simp
  · funext t; simp [add_left_comm]
  · rw [residue_step, residue_step, residue_step, ← mul_assoc, exchange, mul_assoc]

theorem idx_induction {P : Idx n → Prop} (β : Idx n) (zero : P 0)
    (step : ∀ (i j : Fin n) (γ : Idx n), P γ → P (Finsupp.single (i,j) 1 + γ)) : P β := by
  induction β using Finsupp.induction with
  | zero => exact zero
  | single_add g b γ h h' ih =>
    rcases g with ⟨i,j⟩
    clear h h'
    induction b with
    | zero => simpa using ih
    | succ b ih' =>
      rw [add_comm b, Finsupp.single_add, add_assoc]
      exact step i j _ ih'

theorem residue_eq (K : Type*) [Field K] (α β : Idx n)
    (hr : rows α = rows β) (hc : cols α = cols β) : residue K α = residue K β := by
  induction β using idx_induction generalizing α with
  | zero =>
    have hz : α = 0 := by
      rw [← Finsupp.degree_eq_zero_iff, Finsupp.degree_eq_sum, Fintype.sum_prod_type]
      change ∑ i, rows α i = 0
      rw [hr]
      simp [rows]
    rw [hz]
  | step i j β ih =>
    obtain ⟨γ, h₁, h₂, h₃⟩ := align K α i j (by simp [hr]) (by simp [hc])
    have hr' : rows γ = rows β := by
      funext t
      simpa only [rows_add, add_right_inj] using congrFun (h₁.symm.trans hr) t
    have hc' : cols γ = cols β := by
      funext t
      simpa only [cols_add, add_right_inj] using congrFun (h₂.symm.trans hc) t
    rw [h₃, residue_step, ih γ hr' hc']

theorem reduce_to_boards [CharZero K] (p : Poly K n)
    (hp : act p (target K n).val = 0) : p ∈ quadIdeal K n := by
  let P := (Ideal.Quotient.mkₐ K (quadIdeal K n)).toLinearMap
  have hs (α : Idx n) (_ : α ∈ p.support) (hg : Good α) :
      ∃ s : Data n, rows α = rows (graph s) ∧ cols α = cols (graph s) := by
    obtain ⟨s, hr, hc⟩ := board_of_good α hg rfl
    exact ⟨forget s, hr, hc⟩
  have he := reconstruct id Function.injective_id P p (residue_bad K) (residue_eq K) hs
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change P p = 0
  rw [he]
  simp [hp]

theorem component_quad (p : Poly K n) (q : Op K n 2) :
    homogeneousComponent 2 (p * q.val) = constantCoeff p • q.val := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    by_cases h : α = 0
    · subst α
      rw [← C_apply, homogeneousComponent_C_mul, homogeneousComponent_eq_self q.property,
        constantCoeff_C, MvPolynomial.smul_eq_C_mul]
    · have hm : (monomial α c * q.val).IsHomogeneous (α.degree + 2) :=
        (isHomogeneous_monomial c rfl).mul q.property
      have hd : 2 ≠ α.degree + 2 := by
        have := mt (Finsupp.degree_eq_zero_iff α).mp h
        omega
      rw [homogeneousComponent_of_mem hm, ite_eq_right hd, constantCoeff_monomial,
        ite_eq_right h, zero_smul]
  | add p r ihp ihr =>
    rw [add_mul, map_add, ihp, ihr, map_add, add_smul]

theorem quad_part {p : Poly K n} (hp : p ∈ quadIdeal K n) :
    homogeneousComponent 2 p ∈
      Submodule.span K ((opSpace K n 2).subtype '' (axisSq K n ∪ rectDiff K n)) := by
  let S := (opSpace K n 2).subtype '' (axisSq K n ∪ rectDiff K n)
  have hm (a : Poly K n) : homogeneousComponent 2 (a * p) ∈ Submodule.span K S := by
    change p ∈ Submodule.span (Poly K n) S at hp
    induction hp using Submodule.span_induction generalizing a with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      rw [Submodule.subtype_apply, component_quad]
      exact (Submodule.span K S).smul_mem _
        (Submodule.subset_span ⟨q, hq, rfl⟩)
    | zero => simp
    | add x y _ _ ihx ihy =>
      rw [mul_add, map_add]
      exact Submodule.add_mem _ (ihx a) (ihy a)
    | smul r x _ ih =>
      rw [smul_eq_mul, ← mul_assoc]
      exact ih (a * r)
  simpa only [one_mul] using hm 1

end Board

open Board

/-- The ordinary full apolar ideal, and the exact span in degree two. -/
theorem target_ann (K : Type*) [Field K] [CharZero K] (n : ℕ) (n2 : 2 ≤ n) :
    annihilatorIdeal (target K n).val =
      Ideal.span ((opSpace K n 2).subtype '' (axisSq K n ∪ rectDiff K n)) ∧
    J_phys K n n2 = Submodule.span K (axisSq K n ∪ rectDiff K n) := by
  have hle : annihilatorIdeal (target K n).val ≤ quadIdeal K n :=
    fun p hp => reduce_to_boards p hp
  constructor
  · refine le_antisymm hle (Ideal.span_le.mpr ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact (mem_Ann _ n2 q).mp (target_ann_mem K n n2 hq)
  · refine le_antisymm ?_ (Submodule.span_le.mpr (target_ann_mem K n n2))
    intro q hq
    have h := quad_part (hle (show q.val ∈ annihilatorIdeal (target K n).val from
      (mem_Ann _ n2 q).mp hq))
    rw [homogeneousComponent_eq_self q.property, ← Submodule.map_span,
      Submodule.mem_map] at h
    obtain ⟨q', hq', he⟩ := h
    exact (show q' = q from Subtype.ext he) ▸ hq'

end PermExit1
