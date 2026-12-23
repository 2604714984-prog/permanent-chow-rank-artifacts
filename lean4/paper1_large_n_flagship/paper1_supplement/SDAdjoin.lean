import PermExit1P3C.EvalBase

/-! The additional product at the end of the recovery lemma.
The old directions are kept at every old coordinate. -/
noncomputable section
namespace Paper1.Adjoin
open PermExit1P3C MvPolynomial Finset
universe u v
variable {K : Type u} [Field K] [CharZero K] {n : ℕ}
  {ι : Type v} [Fintype ι] {L : ι → Parent K n}

def added (K : Type u) [Field K] (g : Cell n) : Parent K n :=
  fun _ h => if h = g then 1 else 0

def family (L : ι → Parent K n) (g : Cell n) : Option ι → Parent K n
  | none => added K g
  | some i => L i

def extend (D : GridLift K n ι L) (g : Cell n) :
    GridLift K n (Option ι) (family L g) where
  d i := i.elim (fun _ => 0) D.d
  eq h := by
    rw [Fintype.sum_option]
    simpa [Option.elim,family] using D.eq h

theorem invisible (D : GridLift K n ι L) (g : Cell n) (hn : 3 ≤ n) {j : ℕ}
    (hj : 1 ≤ j ∧ j ≤ n) (u : evalSpace K n true j) :
    (∀ i h, (extend D g).d (some i) h = D.d i h) ∧
    (∀ h, (extend D g).d none h = 0) ∧
    (marked K n _ _ hn (extend D g)).e none j u = 0 ∧
    (term K n (family L g none)).val = (X g)^n ∧
    pderiv g (term K n (family L g none)).val = (n : Poly K n) * (X g)^(n-1) ∧
    pderiv g (term K n (family L g none)).val ≠ 0 := by
  have h : (term K n (family L g none)).val = (X g)^n := by
    change (∏ _t : Fin n, linearForm K n (fun k => if k = g then 1 else 0)) = _
    simp [linearForm,ite_mul]
  refine ⟨fun _ _ => rfl,fun _ => rfl,?_,h,?_⟩
  · rw [marked_e_true (extend D g) hj]
    apply sum_eq_zero
    intro i _
    change opTransport _ (mulOp _ _ _ _ _ 0) = _
    rw [map_zero,map_zero]
  · rw [h,pderiv_pow,pderiv_X_self,mul_one]
    exact ⟨rfl,mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (X_ne_zero _))⟩

end Paper1.Adjoin
