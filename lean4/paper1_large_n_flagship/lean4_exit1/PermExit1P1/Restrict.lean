module

public import PermExit1P1.OrderedCommutator
public import PermExit1P1.Padding
public import PermExit1P1.TraceLoss

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N D j q : ℕ} {c : ℝ}

def layerIndex (N q : ℕ) : Slice N q ↪ Board N := ⟨Subtype.val, Subtype.val_injective⟩

def liftLayer (N q : ℕ) := coordinate (layerIndex N q)

def onLayer (q : ℕ) (M : Op N) := M.submatrix (fun a : Slice N q => a.val)
  (fun a : Slice N q => a.val)

theorem layerEntry {I : Type} (F : Matrix I (Board N) ℂ) (i : I) (a : Slice N q) :
    (F * liftLayer N q) i a = F i a.val := by
  rw [Matrix.mul_apply,sum_eq_single a.val]
  · simp [liftLayer,coordinate,layerIndex]
  · intro b _ hb; simp [liftLayer,coordinate,layerIndex,hb]
  · simp

theorem liftLeft {I : Type} (M : Matrix (Slice N q) I ℂ) (b : Slice N q) (i : I) :
    (liftLayer N q * M) b.val i = M b i := by
  simp [Matrix.mul_apply,liftLayer,coordinate,layerIndex,ite_mul,Subtype.val_inj]

theorem liftZero {I : Type} (M : Matrix (Slice N q) I ℂ) {b : Board N} (i : I)
    (h : b.card ≠ q) : (liftLayer N q * M) b i = 0 := by
  have he (a : Slice N q) : b ≠ a.val := by rintro rfl;exact h a.property
  simp [Matrix.mul_apply,liftLayer,coordinate,layerIndex,he]

theorem liftIsometry (N q : ℕ) : (liftLayer N q)ᴴ * liftLayer N q = 1 := by
  ext i j
  rw [layerEntry,Matrix.one_apply]
  simp [conjTranspose_apply,liftLayer,coordinate,layerIndex,Subtype.val_inj,eq_comm]

theorem restrictLayer (q : ℕ) (M : Op N) :
    onLayer q M = (liftLayer N q)ᴴ * M * liftLayer N q := by
  ext i j
  rw [layerEntry]
  rw [Matrix.mul_apply,sum_eq_single i.val]
  · simp [onLayer,conjTranspose_apply,liftLayer,coordinate,layerIndex]
  · intro b _ hb; simp [conjTranspose_apply,liftLayer,coordinate,layerIndex,hb]
  · simp

theorem intertwineCubic {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {M : Matrix I I ℂ} {R : Matrix J J ℂ} {E : Matrix I J ℂ}
    (h : M * E = E * R) : cubic M * E = E * cubic R := by
  have he : (1-M) * E = E * (1-R) := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h]
  have hp (k : ℕ) : (1-M)^k * E = E * (1-R)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ,Matrix.mul_assoc,he,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  simp only [cubic,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,hp,he]

namespace SpectralData
variable (S : SpectralData N D j c)

theorem liftT (q : ℕ) :
    S.T * liftLayer N q = liftLayer N q * onLayer q S.T := by
  ext Y X
  rw [layerEntry]
  by_cases h : Y.card = q
  · exact (liftLeft (onLayer q S.T) ⟨Y,h⟩ X).symm
  rw [liftZero _ X h,S.expandT,Matrix.smul_apply,Matrix.sum_apply]
  refine smul_eq_zero_of_right _ (sum_eq_zero fun a _ => ?_)
  rw [Matrix.sum_apply]
  refine sum_eq_zero fun b _ => ?_
  rw [Matrix.smul_apply,forwardEntry]
  split
  next he =>
    have h1 := congrArg Finset.card he.2.2
    rw [card_sdiff_of_subset he.1,card_sdiff_of_subset he.2.1,X.property,
      a.property,b.property] at h1
    have h2 := card_le_card he.1
    have h3 := card_le_card he.2.1
    rw [a.property] at h2
    rw [b.property,X.property] at h3
    omega
  exact smul_zero _

theorem liftA (ν : Fin S.count) :
    S.A ν * liftLayer N j = liftLayer N (j+D) * S.B ν := by
  ext Y X
  rw [layerEntry]
  by_cases h : Y.card = j+D
  · exact (liftLeft (S.B ν) ⟨Y,h⟩ X).symm
  rw [liftZero _ X h,A,Matrix.sum_apply]
  refine sum_eq_zero fun a _ => ?_
  rw [Matrix.smul_apply,raisingAlt]
  split
  next he =>
    exfalso
    apply h
    rw [← he.2,card_union_of_disjoint he.1,X.property,a.property,add_comm]
  exact smul_zero _

end SpectralData

end Perm86.P1
