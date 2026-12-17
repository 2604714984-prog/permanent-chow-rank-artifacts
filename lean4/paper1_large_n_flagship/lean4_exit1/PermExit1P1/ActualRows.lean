module
public import PermExit1P1.EvenGain

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j v : ℕ} {c : ℝ}

def swapMatrix (Q : LayerOp N D) (R : Slice N v) : SquareMatrix N :=
  ∑ C : Slice N (D-(1+v)), (blockMatrix Q C.val 1 v R).submatrix (oneSite N) (oneSite N)

theorem swapNorm (Q : LayerOp N D) (hq : contractive Q) (R : Slice N v) :
    ‖swapMatrix Q R‖ ≤ (N:ℝ)^(D-(1+v))*4 := by
  have hc (C : Slice N (D-(1+v))) :
      ‖(blockMatrix Q C.val 1 v R).submatrix (oneSite N) (oneSite N)‖ ≤ 4 := by
    have hh (M : LayerOp N 1) :
        ‖M.submatrix (oneSite N) (oneSite N)‖ ≤ ‖M‖ := by
      apply opUpper _ (norm_nonneg _)
      intro z
      have ht : M.submatrix (oneSite N) (oneSite N) *ᵥ z =
          (M *ᵥ (z ∘ (oneSite N).symm)) ∘ oneSite N := by
        funext i
        simp only [Function.comp_apply,mulVec,dotProduct,submatrix_apply]
        rw [← Equiv.sum_comp (oneSite N)]
        simp
      rw [ht]
      exact (sqrt_le_sqrt (pullEnergy (oneSite N).toEmbedding _)).trans
        ((opAction M _).trans (mul_le_mul_of_nonneg_left
          (sqrt_le_sqrt (pullEnergy (oneSite N).symm.toEmbedding _)) (norm_nonneg _)))
    refine (hh _).trans ?_
    unfold blockMatrix
    split
    · exact (crossNorm (u := 1) Q hq (C.val ∪ R.val)).trans (by norm_num)
    simp
  refine (norm_sum_le ..).trans ((sum_le_sum fun C _ => hc C).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,sliceCard]
  gcongr
  exact_mod_cast Nat.choose_le_pow _ _

theorem swapOff (Q : LayerOp N D) (R : Slice N v) (i : Fin N) : swapMatrix Q R i i = 0 := by
  rw [swapMatrix,Matrix.sum_apply]
  refine sum_eq_zero fun C _ => ?_
  rw [submatrix_apply,blockMatrix]
  split
  · rw [crossQ,of_apply]
    exact ite_eq_right (not_disjoint_iff.mpr ⟨i,mem_singleton_self _,mem_singleton_self _⟩)
  rfl

def delVec (e : Signs N) (i : Fin N) := recover (false,true) (e i)

theorem swapForm (Q : LayerOp N D) (v : ℕ) (e : Signs N) :
    typeForm Q 1 v e = ∑ i, addSymbol i e *
      ∑ R : Slice N v, letters (true,true) e R.val * (swapMatrix Q R *ᵥ delVec e) i := by
  unfold typeForm wordSum
  simp_rw [← Equiv.sum_comp (oneSite N)]
  simp only [swapMatrix,mulVec,dotProduct,Matrix.sum_apply,submatrix_apply,Finset.sum_mul,
    Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun R _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun C _ => ?_
  simp only [wordValue,show ∀ i, (oneSite N i).val = {i} from fun _ => rfl,
    letters,prod_singleton,addSymbol,delVec]
  ring

namespace SpectralData
variable (S : SpectralData N D j c)

def fixedMat := S.xCoef 1 0 • swapMatrix S.Q (⟨∅,rfl⟩ : Slice N 0)
def varyingMat (k : Fin N) := (4*S.xCoef 1 1) • swapMatrix S.Q (oneSite N k)
def actualMat (r : Bits N) := S.fixedMat + randomSum S.varyingMat r
def actualG (i : Fin N) (e : Signs N) :=
  (S.actualMat (fun k => (e k).2.2) *ᵥ delVec e) i

theorem flipG (i : Fin N) (e : Signs N) : S.actualG i (siteFlip i e) = S.actualG i e := by
  have he : (fun k => (siteFlip i e k).2.2) = fun k => (e k).2.2 := by
    funext k; unfold siteFlip; split <;> rfl
  have h (r) : S.actualMat r i i = 0 := by
    simp [actualMat,fixedMat,varyingMat,randomSum,Matrix.sum_apply,Matrix.smul_apply,swapOff]
  rw [actualG,actualG,he,mulVec,mulVec,dotProduct,dotProduct]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · simp [hk,h]
  simp [delVec,siteFlip,hk]

theorem actualSymbol : exchangeSymbol S.actualG =
    S.xCoef 1 0 • typeForm S.Q 1 0 + S.xCoef 1 1 • typeForm S.Q 1 1 := by
  let : Unique (Slice N 0) :=
    ⟨⟨⟨∅,rfl⟩⟩,fun A => Subtype.ext (card_eq_zero.mp A.property)⟩
  funext e
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,swapForm,Fintype.sum_unique,
    ← Equiv.sum_comp (oneSite N),exchangeSymbol,actualG,actualMat,add_mulVec,Pi.add_apply,
    fixedMat,randomSum,sum_mulVec,smul_mulVec,varyingMat,Finset.sum_apply,
    Finset.mul_sum,mul_add,sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    change _ = _ * (_ * (letters _ e ∅ * (swapMatrix S.Q (⟨∅,rfl⟩ : Slice N 0) *ᵥ _) _))
    rw [letters,prod_empty]
    ring
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [letters,show (oneSite N k).val = {k} from rfl,prod_singleton,recover]
  ring

theorem noDouble (h : 1 = D) : typeForm S.Q 1 1 = 0 := by
  funext e
  rw [typeByPair]
  refine sum_eq_zero fun A _ => sum_eq_zero fun B _ => sum_eq_zero fun R _ => ?_
  refine ite_eq_right fun t => ?_
  have ha := card_sdiff_add_card_inter A.val B.val
  have hr := card_le_card t.1
  rw [A.property,t.2] at ha
  rw [R.property] at hr
  omega

def tailCoef := dropSwap (dropLow S.xCoef)

theorem actualRemainder :
    S.remainder ((j:ℝ)/N) S.actualG S.exchangeZero =
      frameMap N j (seriesForm S.Q S.tailCoef) := by
  have ht := S.lowSeries S.xCoef j
  rw [S.frameX,S.zeroX,seriesSplit _ _ 1 S.degree.1
    (fun he => by rw [S.noDouble he,smul_zero]),add_assoc] at ht
  have he : dropLow S.xCoef 1 0 • typeForm S.Q 1 0 +
      dropLow S.xCoef 1 1 • typeForm S.Q 1 1 = exchangeSymbol S.actualG := S.actualSymbol.symm
  rw [he,map_add] at ht
  rw [remainder,ht]
  change _ + frameMap N j (exchangeSymbol S.actualG) + _ -
    frameMap N j (exchangeSymbol S.actualG) - _ = _
  rw [add_sub_right_comm,add_sub_cancel_right,add_sub_cancel_right]
  rfl

end SpectralData

end Perm86.P1
