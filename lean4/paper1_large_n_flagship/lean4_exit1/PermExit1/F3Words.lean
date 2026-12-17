module

public import PermExit1.F3Mark
public import Mathlib.Tactic.Abel

set_option maxHeartbeats 550000
@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset TensorProduct MvPolynomial

variable {K : Type*} [Field K] {n d : ℕ}

theorem noGrade (P : Parent K n) {j : ℕ} (hj : n < j) (x : Op K n j) :
    slotMap P x.val = 0 := by
  funext S
  exact slotMap_support P x S (ne_of_lt ((card_finset_fin_le S).trans_lt hj))

def capture (P : Parent K n) (j : ℕ) (h : j ≤ n) :
    Poly K n →ₗ[K] Phi P j h :=
  (Classical.choose (LinearMap.exists_extend
    (LinearMap.id : Phi P j h →ₗ[K] Phi P j h))).comp
    ((Bridge.select K (Subtype.val : Sub (Fin n) j → _)).comp (slotMap P))

theorem capture_op (P : Parent K n) (j : ℕ) (h : j ≤ n) (x : Op K n j) :
    capture P j h x.val = (phi P j h).rangeRestrict x :=
  LinearMap.congr_fun (Classical.choose_spec (LinearMap.exists_extend
    (LinearMap.id : Phi P j h →ₗ[K] Phi P j h))) ((phi P j h).rangeRestrict x)

def word (P : Parent K n) (n2 : 2 ≤ n) (j : ℕ) (h : j ≤ n) :
    Op K n 1 →ₗ[K] Poly K n →ₗ[K] MarkLayer P n2 j h :=
  ((TensorProduct.mk K (Op K n 1) ↥(Phi P j h)).compl₂ (capture P j h)).compr₂
    (markRelations P n2 j h).mkQ

variable (P : Parent K n) (n2 : 2 ≤ n) (h : d+2 ≤ n)

theorem word_op (f : Op K n 1) (q : Op K n (d+2)) :
    word P n2 (d+2) h f q.val = markedWord P n2 _ h f ((phi P _ h).rangeRestrict q) := by
  change markedWord P n2 _ h f (capture P _ h q.val) = _
  rw [capture_op]

theorem word_zero (a f : Op K n 1) (hf : phi P 1 (by omega) f = 0) (q : Poly K n) :
    word P n2 _ h a (f.val * q) = 0 := by
  have hz : slotMap P f.val = 0 := by rw [← embed_phi P 1 (by omega) f,hf,map_zero]
  have hv : capture P (d+2) h (f.val * q) = 0 := by
    unfold capture
    rw [comp_apply,comp_apply,slotMap_mul,hz,map_zero,LinearMap.zero_apply,map_zero,map_zero]
  change (markRelations P n2 _ h).mkQ (a ⊗ₜ[K] capture P _ h (f.val * q)) = _
  rw [hv,TensorProduct.tmul_zero,map_zero]

theorem expandWord (u : Op K n d) (f : Op K n 1) (Q : J_phys K n n2) :
    (markRelations P n2 _ h).mkQ
      (expandRel P n2 d h ((phi P d (by omega)).rangeRestrict u) (f ⊗ₜ[K] Q)) =
      word P n2 _ h f (Q.val.val * u.val) := by
  rw [mul_comm]
  change markedWord P n2 _ h f (quadPhi P n2 d h Q ((phi P d _).rangeRestrict u)) =
    word P n2 _ h f (mulOp u Q.val).val
  rw [word_op]
  exact congrArg (markedWord P n2 _ h f) (Subtype.ext (phi_mul P h u Q.val).symm)

theorem killRel (u : Op K n d) (t : Cubes K n n2) (ht : cubic K n n2 t = 0) :
    (markRelations P n2 _ h).mkQ (expandRel P n2 d h ((phi P d (by omega)).rangeRestrict u) t) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [markRelations]
  exact Submodule.subset_span ⟨_,_,ht,rfl⟩

def skew (a t : Cell n) : Poly K n →ₗ[K] MarkLayer P n2 (d+2) h :=
  (word P n2 _ h (cellOp K t)).comp (LinearMap.mulLeft K (X a)) -
  (word P n2 _ h (cellOp K a)).comp (LinearMap.mulLeft K (X t))

theorem skew_apply (a t : Cell n) (u : Poly K n) :
    skew P n2 h a t u = word P n2 _ h (cellOp K t) (X a * u) -
    word P n2 _ h (cellOp K a) (X t * u) := rfl

theorem combineSkew (a : Cell n) (f : Op K n 1) (hf : phi P 1 (by omega) f = 0)
    (u : Poly K n) (hz : ∀ t, skew P n2 h a t u = 0) :
    word P n2 _ h f (X a * u) = 0 := by
  have e (t : Cell n) : word P n2 _ h (cellOp K t) (X a * u) =
      word P n2 _ h (cellOp K a) (X t * u) := sub_eq_zero.mp (hz t)
  have he : word P n2 _ h f (X a * u) = word P n2 _ h (cellOp K a) (f.val * u) := by
    obtain ⟨v,rfl⟩ := firstSymbol_surj f
    rw [← cellOp_sum]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      Submodule.coe_sum,Submodule.coe_smul_of_tower,cellOp,sum_mul,smul_mul_assoc]
    exact sum_congr rfl (fun t _ ↦ congrArg (v t • ·) (e t))
  rw [he, word_zero _ _ _ _ _ hf]

end PermExit1.F3
