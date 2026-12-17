module
public import PermExit1P1.ActualRows
public import PermExit1P1.VectorMoment

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j n : ℕ} {c l : ℝ}

def selectBits (N : ℕ) (b : Bool) : Signs N ≃ Bits N × Bits N × Bits N where
  toFun e := (fun i => if b then (e i).1 else (e i).2.1,
    fun i => (e i).2.2,fun i => if b then (e i).2.1 else (e i).1)
  invFun z i := if b then (z.1 i,z.2.2 i,z.2.1 i) else (z.2.2 i,z.1 i,z.2.1 i)
  left_inv := by intro e; cases b <;> rfl
  right_inv := by intro e; cases b <;> rfl

theorem delBound {B : ℝ} (hl : 1 ≤ l) (A : Bits N → SquareMatrix N)
    (h : VecBound l B (fun e : Bits N × Bits N => A e.1 *ᵥ signsVector e.2)) :
    VecBound l (4*B) (fun e : Signs N => A (fun i => (e i).2.2) *ᵥ delVec e) := by
  have t := ((h.lift (selectBits N false)).scale 2).plus
    ((h.lift (selectBits N true)).scale (2*Complex.I)) hl
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,show 2*B+2*B=4*B by ring] at t
  convert t using 1
  funext e
  have he : delVec e = (2:ℂ) • signsVector (fun i => (e i).1) +
      (2*Complex.I) • signsVector (fun i => (e i).2.1) := by
    funext i
    simp only [delVec,recover,Pi.add_apply,Pi.smul_apply,smul_eq_mul,signsVector]; ring
  rw [he,mulVec_add,mulVec_smul,mulVec_smul]
  rfl

def matrixPrice (D : ℕ) (c : ℝ) := 16 * gainCost D c
def rowPrice (D : ℕ) (c : ℝ) := 8 * ((1+2*exp 2)*matrixPrice D c) * (4 + 16*exp 1)

namespace SpectralData
variable (S : SpectralData N D j c)

def modelFixed := (((N:ℝ)/delta N j:ℝ):ℂ) • S.fixedMat
def modelRandom (k : Fin N) := ((N:ℂ)^2) • S.varyingMat k

theorem degOne (hd : D = 1) (k : Fin N) : S.varyingMat k = 0 := by
  have he : swapMatrix S.Q (oneSite N k) = 0 := by
    ext i t
    rw [swapMatrix,Matrix.sum_apply,Matrix.zero_apply]
    refine sum_eq_zero fun C _ => ?_
    rw [submatrix_apply,blockMatrix]
    split
    · rw [crossQ,of_apply]
      have hf : ¬fits D (C.val ∪ (oneSite N k).val) (oneSite N i).val := by
        intro h
        have hh := h.2
        rw [card_union_of_disjoint h.1,(oneSite N i).property] at hh
        have ht := card_le_card (subset_union_right (s₁ := C.val) (s₂ := (oneSite N k).val))
        rw [(oneSite N k).property] at ht
        omega
      simp [rawQ,hf]
    rfl
  rw [varyingMat,he,smul_zero]

theorem models (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) :
    ‖S.modelFixed‖ ≤ matrixPrice D c ∧ (∀ i, ‖S.modelRandom i‖ ≤ matrixPrice D c) ∧
    RowModel D (delta N j) S.modelFixed S.modelRandom (fun _ => S.fixedMat) ∧
    RowModel D (delta N j) 0 S.modelRandom (randomSum S.varyingMat) := by
  have hd := S.degree.1
  have hn : 0 < N := hd.trans S.degree.2
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hd' := deltaPos j hn
  have hg := gainPos D S.positive
  refine ⟨?_,?_,Or.inl fun r => ?_,?_⟩
  · rw [modelFixed,fixedMat,norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (swapNorm _ S.coefficient.2.2.1 _) (norm_nonneg _)) (by positivity)).trans ?_
    have hx := S.evenGain (u := 1) (v := 0) lo hi hd ⟨0,rfl⟩
    calc
      _ = 4*(‖S.xCoef 1 0‖*(N:ℝ)^D)/delta N j := by
        rw [show (N:ℝ)^D = (N:ℝ)^(D-(1+0))*(N:ℝ) by rw [← pow_succ];congr;omega]
        ring
      _ ≤ _ := by rw [div_le_iff₀ hd',matrixPrice]; nlinarith
  · intro i
    by_cases h : D = 1
    · rw [modelRandom,S.degOne h,smul_zero,norm_zero,matrixPrice]; positivity
    rw [modelRandom,varyingMat,norm_smul,norm_smul,norm_pow,Complex.norm_natCast,norm_mul,
      Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (swapNorm _ S.coefficient.2.2.1 _) (by positivity)) (by positivity)).trans ?_
    calc
      _ = 16*(‖S.xCoef 1 1‖*(N:ℝ)^D) := by
        rw [show (N:ℝ)^D = (N:ℝ)^(D-(1+1))*(N:ℝ)^2 by rw [← pow_add];congr;omega]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (S.xNorm lo hi (by omega)) (by norm_num)
  · rw [modelFixed,smul_smul,← Complex.ofReal_mul,show delta N j/N*((N:ℝ)/delta N j) = 1 by
      field_simp,Complex.ofReal_one,one_smul]
  by_cases h : D = 1
  · left; intro r; simp [randomSum,S.degOne h]
  refine Or.inr ⟨by omega,fun r => ?_⟩
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [randomSum,modelRandom,Finset.smul_sum,smul_smul]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  push_cast
  field_simp

end SpectralData

end Perm86.P1
