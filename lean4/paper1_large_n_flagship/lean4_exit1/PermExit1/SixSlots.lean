module

public import PermExit1.Roots

/-! A nontrivial inner radical with six labelled slots. -/
@[expose] public section
noncomputable section
namespace PermExit1
open MvPolynomial Finset
variable (K : Type*) [Field K] [CharZero K]

def sixSlots : Parent K 6 :=
  ![Pi.single (0,0) 1, Pi.single (0,1) 1, Pi.single (0,0) 1 + Pi.single (0,1) 1,
    Pi.single (0,2) 1, Pi.single (0,2) 1, Pi.single (0,2) 1]

def sixOp : Op K 6 2 :=
  let x : Op K 6 1 := ⟨X (0,0), isHomogeneous_X _ _⟩
  let y : Op K 6 1 := ⟨X (0,1), isHomogeneous_X _ _⟩
  mulOp x x + mulOp y y - mulOp x y

omit [CharZero K] in
theorem sixVal : (sixOp K).val =
    X (0,0) * X (0,0) + X (0,1) * X (0,1) - X (0,0) * X (0,1) := rfl

omit [CharZero K] in
theorem sixLinear (g : Cell 6) :
    (linear K 6 (Pi.single g 1)).val = X g := by
  simp [linear_apply, Pi.single_apply, ite_smul]

set_option maxHeartbeats 1200000 in
theorem sixSlots_inner : inner (sixSlots K) 2 (by decide) ≠ ⊥ := by
  let a := sixOp K
  let L := sixSlots K
  have ha : a ∈ Ann (term L) 2 (by decide) := by
    rw [mem_Ann, term_apply]
    simp only [L, sixSlots, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Finset.univ_eq_empty, prod_empty, mul_one, map_add, Submodule.coe_add, sixLinear]
    simp [a, sixVal, act_mul, act_X, pderiv_X]
    ring
  rw [← read_ker] at ha
  rw [LinearMap.mem_ker, read, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at ha
  have hm : phi L 2 (by decide) a ∈ inner L 2 (by decide) := ha
  intro hz
  rw [show inner L 2 (by decide) = ⊥ from hz, Submodule.mem_bot] at hm
  let s : Sub (Fin 6) 2 := ⟨{0,1}, by decide⟩
  have he := congrFun hm s
  rw [phi_eval] at he
  simp [s, L, sixSlots, sixLinear, a, sixVal, act_mul, act_X, pderiv_X] at he

end PermExit1
