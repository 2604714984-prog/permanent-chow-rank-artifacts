module

public import PermExit1P1.Support

public import PermExit1P1.Centering

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


abbrev LayerOp (N q : ℕ) := Matrix (Slice N q) (Slice N q) ℂ
abbrev Space (N q : ℕ) := Submodule ℂ (Slice N q → ℂ)

variable {N D j q : ℕ} {c : ℝ}

def normalized (M : LayerOp N q) := M.trace / (N.choose q : ℂ)

def densityOf (V : Space N q) := (finrank ℂ V : ℝ) / N.choose q

def multiplyBy (j : ℕ) (u : Slice N D → ℂ) : Matrix (Slice N (j+D)) (Slice N j) ℂ :=
  (∑ a : Slice N D, u a • raiseSet a.val).submatrix Subtype.val Subtype.val

def productSpace (W : Space N D) (V : Space N j) : Space N (j+D) :=
  Submodule.span ℂ {z | ∃ u ∈ W, ∃ x ∈ V, multiplyBy j u *ᵥ x = z}

namespace SpectralData

variable (S : SpectralData N D j c)

def B (ν : Fin S.count) := multiplyBy j (S.u.col ν)
def push (P : LayerOp N j) : LayerOp N (j+D) :=
  (S.plus:ℂ)⁻¹ • ∑ ν, S.B ν * P * (S.B ν)ᴴ

def pull (R : LayerOp N (j+D)) : LayerOp N j :=
  (S.minus:ℂ)⁻¹ • ∑ ν, (S.B ν)ᴴ * R * S.B ν

def output := S.push 1

theorem columnsRange : S.Q.mulVecLin.range = S.u.mulVecLin.range := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Q,mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · exact (rank_self_mul_conjTranspose S.u).symm.le

theorem rangePush {W : Space N D} {V : Space N j} (hw : S.Q.mulVecLin.range ≤ W)
    (P : LayerOp N j) (hv : P.mulVecLin.range ≤ V) :
    (S.push P).mulVecLin.range ≤ productSpace W V := by
  rw [S.columnsRange] at hw
  rintro _ ⟨x,rfl⟩
  rw [mulVecLin_apply,push,smul_mulVec,sum_mulVec]
  apply Submodule.smul_mem
  refine Submodule.sum_mem _ fun ν _ => ?_
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact Submodule.subset_span ⟨S.u.col ν,hw ⟨Pi.single ν 1, by rw [mulVecLin_apply, mulVec_single_one]⟩,
    _,hv ⟨_, rfl⟩,rfl⟩

theorem offLayer (ν : Fin S.count) (X : Slice N (j+D)) (Y : Board N)
    (hY : Y.card ≠ j) : S.A ν X.val Y = 0 := by
  rw [A,Matrix.sum_apply]
  refine sum_eq_zero fun a _ => ?_
  rw [Matrix.smul_apply,raiseSet,Matrix.of_apply]
  split_ifs with h
  · exfalso
    apply hY
    rw [← h.2,card_sdiff_of_subset h.1,X.property,a.property]
    omega
  exact smul_zero _

theorem compression : S.output = S.T.submatrix Subtype.val Subtype.val := by
  ext X Y
  simp only [output,push,Matrix.mul_one,T,submatrix_apply,Matrix.smul_apply,Matrix.sum_apply]
  congr 1
  refine sum_congr rfl fun ν _ => ?_
  rw [Matrix.mul_apply,Matrix.mul_apply,
    ← Fintype.sum_subtype_add_sum_subtype (fun Z : Board N => Z.card = j)]
  rw [sum_eq_zero (s := (univ : Finset {Z : Board N // ¬Z.card = j}))
    (fun Z _ => by rw [S.offLayer ν X Z.val Z.property,zero_mul]),add_zero]
  rfl

theorem pushPos {P : LayerOp N j} (hp : P.PosSemidef) : (S.push P).PosSemidef := by
  apply PosSemidef.smul
  · exact posSemidef_sum _ (fun ν _ => hp.mul_mul_conjTranspose_same (S.B ν))
  · rw [← Complex.ofReal_inv, Complex.zero_le_real]
    exact inv_nonneg.mpr S.positiveConstants.2.1.le

theorem outputPos : S.output.PosSemidef := S.pushPos PosSemidef.one

theorem pushLe {P : LayerOp N j} (hp : P ≤ 1) : S.push P ≤ S.output := by
  have h := S.pushPos (Matrix.le_iff.mp hp)
  rw [Matrix.le_iff,output]
  simpa only [push, Matrix.mul_sub, Matrix.sub_mul, sum_sub_distrib, smul_sub] using h

theorem adjointTrace (P : LayerOp N j) (R : LayerOp N (j+D)) :
    normalized (P*S.pull R) = normalized (S.push P*R) := by
  have he : (S.minus:ℂ)*N.choose j = (S.plus:ℂ)*N.choose (j+D) := by
    exact_mod_cast S.balance
  have rot (ν) : (P*((S.B ν)ᴴ*R*S.B ν)).trace = (S.B ν*P*(S.B ν)ᴴ*R).trace := by
    rw [← Matrix.mul_assoc,trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [normalized,pull,push,Matrix.mul_smul,Matrix.smul_mul,
    Finset.sum_mul,Finset.mul_sum,trace_smul,trace_sum,smul_eq_mul,rot]
  simp only [← Finset.mul_sum]
  rw [inv_mul_eq_div,inv_mul_eq_div,div_div,div_div,he]

theorem fullTrace (R : LayerOp N (j+D)) :
    normalized (S.pull R) = normalized (R*S.output) := by
  have h := S.adjointTrace 1 R
  rw [one_mul, normalized, normalized, trace_mul_comm (S.push 1) R] at h
  exact h

theorem killKernel : S.pull (kernelPart S.outputPos) = 0 := by
  have h := S.fullTrace (kernelPart S.outputPos)
  rw [normalized, normalized,(kernelLaws S.outputPos).2.1,trace_zero,zero_div] at h
  have hj := S.room
  have h1 : (N.choose j:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show j ≤ N by omega)).ne'
  have hp : (S.pull (kernelPart S.outputPos)).PosSemidef := by
    apply PosSemidef.smul
    · exact posSemidef_sum _ fun ν _ =>
        (kernelLaws S.outputPos).1.conjTranspose_mul_mul_same (S.B ν)
    · rw [← Complex.ofReal_inv,Complex.zero_le_real]
      exact inv_nonneg.mpr S.positiveConstants.2.2.le
  exact hp.trace_eq_zero_iff.mp ((div_eq_zero_iff.mp h).resolve_right h1)

theorem fourthTrace :
    normalized (S.pull (cubic S.output) - 1) = -normalized ((1-S.output)^4) := by
  have hj := S.room
  have h1 : (N.choose j:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show j ≤ N by omega)).ne'
  have h2 : (N.choose (j+D):ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have h := S.fullTrace (cubic S.output)
  rw [fourthIdentity,normalized,normalized,trace_sub,trace_one,sliceCard,sub_div,div_self h2] at h
  rw [normalized,trace_sub,trace_one,sliceCard,sub_div,h,div_self h1,normalized]
  ring

end SpectralData

def Centers (S : SpectralData N D j c) : Prop :=
    S.minus * N.choose j = S.plus * N.choose (j+D) ∧
    ∀ q ≤ N, let θ := (q:ℂ)/N
      layerTrace q S.T = (S.total:ℂ)*q.choose D / ((S.plus:ℂ)*N.choose D) ∧
      layerTrace q S.U = (S.total:ℂ)*(N-q).choose D / ((S.minus:ℂ)*N.choose D) ∧
      S.zeroLetter θ / S.plus = (S.total:ℂ)*θ^D / S.plus ∧
      S.zeroLetter (1-θ) / S.minus = (S.total:ℂ)*(1-θ)^D / S.minus ∧
      S.centeredExpansion θ

theorem part1_2 (S : SpectralData N D j c) (W : Space N D) (V : Space N j)
    (hw : S.Q.mulVecLin.range ≤ W) (P : LayerOp N j)
    (ph : Pᴴ = P) (pp : P * P = P) (pv : P.mulVecLin.range = V) :
    Centers S ∧ (S.push P).PosSemidef ∧ S.push P ≤ S.output ∧
    S.pull (kernelPart S.outputPos) = 0 ∧
    (S.push P * cubic S.output).trace ≤ (S.push P * supportInv S.outputPos).trace ∧
    (S.push P * supportInv S.outputPos).trace ≤ ((S.push P).rank:ℂ) ∧
    (normalized (P*S.pull (cubic S.output))).re ≤ densityOf (productSpace W V) ∧
    (∀ R, normalized (S.pull R) = normalized (R*S.output)) ∧
    normalized (S.pull (cubic S.output)-1) = -normalized ((1-S.output)^4) := by
  have hpos := posSemidef_conjTranspose_mul_self P
  rw [ph,pp] at hpos
  have hle := posSemidef_conjTranspose_mul_self (1-P)
  rw [conjTranspose_sub,conjTranspose_one,ph,sub_mul,one_mul,mul_sub,
    mul_one,pp,sub_self,sub_zero] at hle
  have hs := S.pushPos hpos
  have hu := S.pushLe (Matrix.le_iff.mpr hle)
  have h1 := supportLower S.outputPos hs hu
  have h2 := supportUpper S.outputPos hs hu
  refine ⟨twoCenters S,hs,hu,S.killKernel,h1,h2,?_,S.fullTrace,S.fourthTrace⟩
  rw [S.adjointTrace,normalized,densityOf]
  have hr : (S.push P).rank ≤ finrank ℂ (productSpace W V) :=
    Submodule.finrank_mono (S.rangePush hw P pv.le)
  have ht := (Complex.le_def.mp (h1.trans h2)).1
  rw [Complex.natCast_re] at ht
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re]
  exact div_le_div_of_nonneg_right (ht.trans (Nat.cast_le.mpr hr)) (by positivity)

end Perm86.P1
