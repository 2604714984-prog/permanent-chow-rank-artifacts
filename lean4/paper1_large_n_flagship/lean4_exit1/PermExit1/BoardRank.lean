module

public import PermExit1.Ideal
public import PermExit1.Polar

/-! First derivative rank in the physical board space. -/
@[expose] public section
noncomputable section
namespace PermExit1
open MvPolynomial Finset

namespace Board

variable {K : Type*} [Field K] {n j : ℕ}

abbrev Cells (s : At n j) := ↥s.1.val × ↥s.2.val

def cell {s : At n j} (g : Cells s) : Cell n := (g.1.val, g.2.val)

/-- Match the remaining rows to the remaining columns, omitting this cell's axes. -/
def deleted {s : At n j} (g : Cells s) : Data n :=
  ⟨(s.1.val.erase g.1.val, s.2.val.erase g.2.val), by
    simp [card_erase_of_mem g.1.property, card_erase_of_mem g.2.property,
      s.1.property, s.2.property]⟩

theorem refill {s : At n j} (g : Cells s) :
    let α := graph (deleted g) + Finsupp.single (cell g) 1
    rows α = rows (graph (forget s)) ∧ cols α = cols (graph (forget s)) := by
  constructor
  · funext i
    simp only [rows_add, rows_graph, deleted, mem_erase, cell, rows_single, forget]
    by_cases h : g.1.val = i
    · subst i
      simp [g.1.property]
    · simp [h, Ne.symm h]
  · funext i
    simp only [cols_add, cols_graph, deleted, mem_erase, cell, cols_single, forget]
    by_cases h : g.2.val = i
    · subst i
      simp [g.2.property]
    · simp [h, Ne.symm h]

theorem collision {s : At n j} {g h : Cells s} (hne : g ≠ h) :
    ¬Good (graph (deleted g) + Finsupp.single (cell h) 1) := by
  intro hg
  apply hne
  apply Prod.ext
  · apply Subtype.ext
    by_contra hn
    have := hg.1 h.1.val
    simp [rows_graph, deleted, cell, Ne.symm hn, h.1.property] at this
  · apply Subtype.ext
    by_contra hn
    have := hg.2 h.2.val
    simp [cols_graph, deleted, cell, Ne.symm hn, h.2.property] at this

def first (p : Hom K n j) : Op K n 1 →ₗ[K] Poly K n :=
  (act.flip p.val).domRestrict _

variable [CharZero K]

theorem detect_cell (p : Hom K n j)
    (hk : ∀ a : Poly K n, act a (target K n).val = 0 → act a p.val = 0)
    {s : At n j} (g h : Cells s) :
    act (monomial (graph (deleted g)) 1) (act (X (cell h)) p.val) =
      if g = h then act (monomial (graph (forget s)) 1) p.val else 0 := by
  rw [← act_mul, X, monomial_mul_monomial, one_mul]
  split
  · rename_i he
    subst h
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
    apply hk
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact action_eq (refill g).1 (refill g).2
  · rename_i he
    exact hk _ (action_zero (collision he))

theorem independent_cells (p : Hom K n j)
    (hk : ∀ a : Poly K n, act a (target K n).val = 0 → act a p.val = 0)
    (s : At n j) (hs : act (monomial (graph (forget s)) 1) p.val ≠ 0) :
    j^2 ≤ Module.finrank K (LinearMap.range (first p)) := by
  let v (g : Cells s) : LinearMap.range (first p) :=
    (first p).rangeRestrict ⟨X (cell g), isHomogeneous_X K _⟩
  have hv : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro w hw g
    have h := congrArg (fun a : LinearMap.range (first p) ↦
      act (monomial (graph (deleted g)) 1) a.val) hw
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
      ZeroMemClass.coe_zero, map_zero] at h
    change (∑ i, w i • act (monomial (graph (deleted g)) 1) (act (X (cell i)) p.val)) = 0 at h
    simp only [detect_cell p hk, smul_ite, smul_zero, Fintype.sum_ite_eq] at h
    exact (smul_eq_zero.mp h).resolve_right hs
  simpa [Cells, s.1.property, s.2.property, pow_two] using hv.fintype_card_le_finrank

theorem rank_of_ann (p : Hom K n j) (hp : p ≠ 0)
    (hk : ∀ a : Poly K n, act a (target K n).val = 0 → act a p.val = 0) :
    j^2 ≤ Module.finrank K (LinearMap.range (first p)) := by
  obtain ⟨α, ha⟩ := support_nonempty.mpr (show p.val ≠ 0 from fun h ↦ hp (Subtype.ext h))
  have hm : act (monomial α 1) p.val ≠ 0 := by
    intro h
    have hz := congrArg constantCoeff h
    rw [act_diag, map_zero] at hz
    exact mul_ne_zero (by
      exact_mod_cast prod_ne_zero_iff.mpr (fun g _ ↦ Nat.factorial_ne_zero (α g)))
      (MvPolynomial.mem_support_iff.mp ha) hz
  have hg : Good α := by
    by_contra h
    exact hm (hk _ (action_zero h))
  obtain ⟨s, hr, hc⟩ := board_of_good α hg
    (show α.degree = j from (IsHomogeneous.degree_eq_sum_deg_support p.property ha).symm)
  apply independent_cells p hk s
  intro hs
  apply hm
  have ht := hk (monomial α 1 - monomial (graph (forget s)) 1) (by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact action_eq hr hc)
  rwa [map_sub, LinearMap.sub_apply, hs, sub_zero] at ht

end Board

variable {K : Type*} [Field K] [CharZero K] {n j : ℕ}

/-- Every operator killing the permanent kills a form subject to the quadrics. -/
theorem kills_of_quadrics (n2 : 2 ≤ n) (p : Hom K n j)
    (hk : ∀ Q ∈ J_phys K n n2, act Q.val p.val = 0) :
    annihilatorIdeal (target K n).val ≤ annihilatorIdeal p.val := by
  rw [(target_ann K n n2).1, Ideal.span_le]
  rintro _ ⟨q, hq, rfl⟩
  exact hk q (target_ann_mem K n n2 hq)

/-- The full system of physical quadrics cuts out exactly the complementary
polars of degree j, including the endpoints j = 0 and j = n. -/
theorem mem_board_iff (n2 : 2 ≤ n) (hj : j ≤ n) (p : Hom K n j) :
    p ∈ LinearMap.range (polarMap (target K n) j hj) ↔
      ∀ Q ∈ J_phys K n n2, act Q.val p.val = 0 := by
  constructor
  · rintro ⟨a, rfl⟩ Q hQ
    rw [polarMap_val, ← act_mul, mul_comm, act_mul, (mem_Ann _ n2 Q).mp hQ, map_zero]
  · intro hk
    rw [mem_polar_iff]
    intro a ha
    have hm : act a.val p.val = 0 :=
      kills_of_quadrics n2 p hk (show a.val ∈ annihilatorIdeal (target K n).val from
        (mem_Ann _ hj a).mp ha)
    rw [hm, map_zero]

/-- A nonzero degree-j polar has j² independent first derivatives. -/
theorem board_rank (n2 : 2 ≤ n) (_hj : j ≤ n) (p : Hom K n j) (hp : p ≠ 0)
    (hk : ∀ Q ∈ J_phys K n n2, act Q.val p.val = 0) :
    j^2 ≤ Module.finrank K (LinearMap.range (Board.first p)) :=
  Board.rank_of_ann p hp (fun a ha ↦ kills_of_quadrics n2 p hk
    (show a ∈ annihilatorIdeal (target K n).val from ha))

end PermExit1
