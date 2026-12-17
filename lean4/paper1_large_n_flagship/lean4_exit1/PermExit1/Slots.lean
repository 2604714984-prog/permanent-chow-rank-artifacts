module

public import PermExit1.F0
public import PermExit1.Square

/-! Evaluation in the actual labelled slots, before either quotient. -/
@[expose] public section
noncomputable section
namespace PermExit1

open MvPolynomial Finset LinearMap

variable {K : Type*} [Field K] {n j k : ℕ} (L : Parent K n)

def subprod (S : Finset (Fin n)) : Hom K n S.card :=
  ⟨∏ t ∈ S, (linear K n (L t)).val, by
    simpa using IsHomogeneous.prod S (fun t => (linear K n (L t)).val)
      (fun _ => 1) (fun t _ => (linear K n (L t)).property)⟩

theorem pderiv_linear (c : Cell n → K) (g : Cell n) :
    pderiv g (linear K n c).val = C (c g) := by
  simp [linear_apply, pderiv_X, Pi.single_apply, MvPolynomial.smul_eq_C_mul]

theorem subprod_derivative (g : Cell n) (S : Finset (Fin n)) :
    pderiv g (subprod L S).val = ∑ t ∈ S, L t g • (subprod L (S.erase t)).val := by
  simp only [subprod]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    rw [prod_insert ht, pderiv_mul, pderiv_linear, C_mul', ih, sum_insert ht, erase_insert ht,
      mul_sum]
    congr 1
    refine sum_congr rfl fun s hs => ?_
    rw [erase_insert_of_ne (show t ≠ s from fun h => ht (h ▸ hs)),
      prod_insert (fun h => ht (mem_of_mem_erase h)), mul_smul_comm]

/-- All subproducts are tested, even for an inhomogeneous input. -/
def slotMap : Poly K n →ₗ[K] Sq K (Fin n) where
  toFun a S := constantCoeff (act a (subprod L S).val)
  map_add' a b := by funext S; simp
  map_smul' c a := by funext S; simp [constantCoeff_smul]

theorem slotMap_apply (a : Poly K n) (S : Finset (Fin n)) :
    slotMap L a S = constantCoeff (act a (subprod L S).val) := rfl

theorem slotMap_support (a : Op K n j) (S : Finset (Fin n)) (h : S.card ≠ j) :
    slotMap L a.val S = 0 := by
  rw [slotMap_apply]
  rcases lt_or_gt_of_ne h with hl | hg
  · rw [act_over hl a (subprod L S), map_zero]
  · rw [constantCoeff_eq]
    apply (act_homogeneous hg.le a (subprod L S)).coeff_eq_zero
    simpa using (Nat.sub_ne_zero_of_lt hg).symm

theorem slotMap_X (g : Cell n) (t : Fin n) : slotMap L (X g) {t} = L t g := by
  simp [slotMap_apply, subprod, pderiv_linear]

theorem slotMap_one : slotMap L 1 = unit K ∅ := by
  funext S
  by_cases h : S = ∅
  · subst S
    simp [slotMap_apply, subprod, unit]
  · rw [slotMap_support L (⟨1, isHomogeneous_one _ _⟩ : Op K n 0) S
      (by simpa using h)]
    simp [unit, h]

theorem slotMap_mul_X (g : Cell n) (a : Poly K n) :
    slotMap L (a * X g) = sqMul (slotMap L (X g)) (slotMap L a) := by
  funext S
  rw [sqMul_singleton _ _ (slotMap_support L (⟨X g, isHomogeneous_X K g⟩ : Op K n 1)) S,
    slotMap_apply, act_mul, act_X, subprod_derivative]
  simp only [map_sum, map_smul, constantCoeff_smul, smul_eq_mul, slotMap_X]
  rfl

theorem slotMap_mul (a b : Poly K n) :
    slotMap L (a * b) = sqMul (slotMap L a) (slotMap L b) := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [C_mul', show C c = c • (1 : Poly K n) by rw [MvPolynomial.smul_eq_C_mul, mul_one],
      map_smul, map_smul, slotMap_one, map_smul, LinearMap.smul_apply, sqMul_one]
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, map_add, LinearMap.add_apply]
  | mul_X a g ha =>
    rw [mul_right_comm, slotMap_mul_X, ha, slotMap_mul_X, sqMul_assoc]

def phi (j : ℕ) (_hj : j ≤ n) : Op K n j →ₗ[K] Layer K (Fin n) j where
  toFun a S := slotMap L a.val S.val
  map_add' a b := by funext S; simp
  map_smul' c a := by funext S; simp

abbrev Phi (j : ℕ) (hj : j ≤ n) := LinearMap.range (phi L j hj)

theorem phi_eval (j : ℕ) (hj : j ≤ n) (a : Op K n j) (S : Sub (Fin n) j) :
    phi L j hj a S = constantCoeff (act a.val (∏ t ∈ S.val, (linear K n (L t)).val)) := rfl

theorem embed_phi (j : ℕ) (hj : j ≤ n) (a : Op K n j) :
    embedLayer (phi L j hj a) = slotMap L a.val := by
  funext S
  by_cases h : S.card = j
  · rw [embedLayer_apply, dite_eq_left h]; rfl
  · rw [embedLayer_ne _ _ h, slotMap_support _ _ _ h]

theorem phi_mul (h : j + k ≤ n) (a : Op K n j) (b : Op K n k) :
    phi L (j+k) h (mulOp a b) =
      layerMul (phi L j (by omega) a) (phi L k (by omega) b) := by
  apply embedLayer_injective
  rw [embedLayer_layerMul, embed_phi, embed_phi, embed_phi, mulOp_val, slotMap_mul]

theorem phi_matrix (j : ℕ) (hj : j ≤ n) (α : Idx n) (hα : α.degree = j) (S : Sub (Fin n) j) :
    phi L j hj ⟨monomial α 1, by
      exact isHomogeneous_monomial _ hα⟩ S =
      (↑(∏ g, (α g).factorial) : K) * (subprod L S.val).val.coeff α :=
  act_diag α _

end PermExit1
