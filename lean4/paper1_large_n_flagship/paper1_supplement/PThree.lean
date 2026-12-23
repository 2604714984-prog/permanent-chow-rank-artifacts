import PDeletionFirst

/-! The four sign products at order three. Indices 0, 1, 2 represent
the paper's rows and columns 1, 2, 3 respectively. -/
noncomputable section
namespace Paper1.Three
open PermExit1 PermExit1.F4_Chi.Char MvPolynomial Finset

set_option maxHeartbeats 1200000
universe u

def triple (x y : Bool) : SigmaN 3 :=
  ⟨fun a => if a = 0 then true else if a = 1 then x else y,
    fun _ ha => ite_eq_left (Fin.ext ha)⟩

def labels : Bool × Bool ≃ SigmaN 3 where
  toFun p := triple p.1 p.2
  invFun s := (s.val 1,s.val 2)
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    funext a
    have h : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases h with rfl|rfl|rfl
    · exact (s.property 0 rfl).symm
    · rfl
    · rfl

variable (K : Type u) [Field K]

theorem weights :
    chi K univ (triple true true) = 1 ∧ chi K univ (triple true false) = -1 ∧
    chi K univ (triple false true) = -1 ∧ chi K univ (triple false false) = 1 := by
  simp [chi,Fin.prod_univ_succ,rowSign,triple]

theorem single_column (s : SigmaN 3) (b : Fin 3) :
    columnProduct K s {b} = X (0,b) + rowSign K s 1 • X (1,b) + rowSign K s 2 • X (2,b) := by
  simp [columnProduct_eq,Fin.sum_univ_succ,sign_first K s 0 rfl,add_assoc]

theorem relation (b : Fin 3) :
    columnProduct K (triple true true) {b} - columnProduct K (triple true false) {b} -
      columnProduct K (triple false true) {b} + columnProduct K (triple false false) {b} = 0 := by
  simp [single_column,rowSign,triple]
  abel

def quad (s : SigmaN 3) := columnProduct K s (univ.erase 2)

/-- Read the coefficient of the physical monomial X_(a,0) X_(b,1). -/
def readCoeff (a b : Fin 3) (s : SigmaN 3) :=
  (quad K s).coeff (Finsupp.single (a,0) 1 + Finsupp.single (b,1) 1)

theorem read_coeff (a b : Fin 3) (s : SigmaN 3) :
    readCoeff K a b s = rowSign K s a * rowSign K s b := by
  have h := coeff_pderiv (i := (b,1)) (quad K s) (Finsupp.single (a,0) 1)
  have size : (univ.erase 2 : Finset (Fin 3)) = {0,1} := by decide
  have e : pderiv (b,1) (quad K s) =
      rowSign K s b • (linear K 3 (signParent s 1 false 0)).val := by
    rw [quad,columnProduct,size,subprod_derivative]
    simp [subprod,signParent,show ({0,1} : Finset (Fin 3)).erase 1 = {0} by decide]
  rw [e,coeff_smul,coeff_linear] at h
  simpa [readCoeff,signParent,Finsupp.single_apply,mul_comm] using h.symm

theorem four_reads (s : SigmaN 3) :
    readCoeff K 0 0 s = 1 ∧ readCoeff K 0 1 s = rowSign K s 1 ∧
    readCoeff K 0 2 s = rowSign K s 2 ∧ readCoeff K 1 2 s = rowSign K s 1 * rowSign K s 2 := by
  simp [read_coeff,sign_first K s 0 rfl]

def selected (p : Bool × Bool) :=
  readCoeff K (if p.1 then 1 else 0) (if p.2 then 2 else 0)

private def free (p : Bool × Bool) : Finset (Fin 3) :=
  if p.1 then (if p.2 then {1,2} else {1}) else if p.2 then {2} else ∅

private theorem selected_eq (p : Bool × Bool) (s : SigmaN 3) :
    selected K p s = chi K (free p) s := by
  rcases p with ⟨x,y⟩
  cases x <;> cases y <;> simp [selected,read_coeff,sign_first K s 0 rfl,chi,free]

variable [CharZero K]

theorem four_orthogonal (p q : Bool × Bool) :
    ∑ s : SigmaN 3, selected K p s * selected K q s = if p = q then 4 else 0 := by
  have avoids : ∀ x, (0 : Fin 3) ∉ free x := by decide
  have inj : ∀ x y, free x = free y ↔ x = y := by decide
  simp_rw [selected_eq]
  rw [orthogonal K (by decide : 3 ≤ 3) _ _ ⟨avoids _,avoids _⟩]
  norm_num [G,inj]

theorem quad_independent : LinearIndependent K (quad K) :=
  (omission_independent K (by decide : 0 < 3)).comp (fun s => (s,2))
    (fun _ _ h => congrArg Prod.fst h)

theorem second_preserved (s : SigmaN 3) :
    (⨆ t : SigmaN 3, D2 (signTerm t (1 : Fin 3 → Kˣ) false).val) =
      ⨆ t : {t : SigmaN 3 // t ≠ s}, D2 (signTerm t.val (1 : Fin 3 → Kˣ) false).val := by
  simp_rw [second_eq]
  exact deletion_polars K s (q := 1) (by decide)

theorem nonzero_coeff (s : SigmaN 3) : (1/4 : K) * chi K univ s ≠ 0 :=
  mul_ne_zero (by norm_num) (prod_ne_zero_iff.mpr fun i _ => F4_0.sign_ne K s i)

theorem partial13 :
    pderiv (0,2) (target K 3).val =
      (1/4 : K) • ∑ s : SigmaN 3, chi K univ s • quad K s := by
  rw [← glynn_sum K 3 (by decide),map_sum,smul_sum]
  apply sum_congr rfl
  intro s _
  have he := read_columns K s 0 rfl {2}
  have e : pderiv (0,2) (signTerm s (1 : Fin 3 → Kˣ) false).val = quad K s := by
    rw [prod_singleton,act_X] at he
    exact he.trans (congrArg (columnProduct K s) (show ({2}ᶜ : Finset (Fin 3)) = univ.erase 2 by decide))
  rw [Derivation.map_smul,e,smul_smul]
  congr 1
  norm_num [signWeight,G,chi]
  ring

end Paper1.Three
