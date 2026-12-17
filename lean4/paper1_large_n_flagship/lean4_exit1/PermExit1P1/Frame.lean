module

public import PermExit1P1.LocalSign

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


variable {N q : ℕ}

def atom (N : ℕ) : ℝ := ((8:ℝ)^N)⁻¹

theorem atomSum (N : ℕ) : ∑ _e : Signs N, atom N = 1 := by
  simp [Signs,Triple,atom]

def representation {m α : Type} [Fintype α] (M : α → Matrix m m ℂ) (f : α → ℂ) :=
  ∑ a, f a • M a

def letterTensor (p : ℝ) (r : Fin N → Letter) : Op N :=
  .of fun X Y => ∏ i, letterOp p (r i) (bit X i) (bit Y i)

def effect (p : ℝ) (e : Signs N) := (atom N : ℂ) • frame p e

theorem recoverDistinct (p : ℝ) (r : Fin N → Letter) :
    representation (effect p) (fun e => ∏ i, recover (r i) (e i)) = letterTensor p r := by
  ext X Y
  let g := fun i e => recover (r i) e * site p e (bit X i) (bit Y i)
  have eq := Fintype.prod_sum g
  unfold g at eq
  simp_rw [siteRecovery,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at eq
  simp only [representation,Matrix.sum_apply,effect,Matrix.smul_apply,smul_eq_mul,
    frame,of_apply,letterTensor]
  simp_rw [mul_left_comm _ (atom N:ℂ), ← mul_sum]
  rw [← eq,atom, Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_ofNat,inv_mul_cancel_left₀
    (by positivity)]

theorem frameMean (p : ℝ) (N : ℕ) : ∑ e : Signs N, effect p e = 1 := by
  have h := recoverDistinct p (fun _ : Fin N => (false,false))
  simp only [representation,recover,prod_const_one,one_smul] at h
  rw [h]
  ext X Y
  rw [letterTensor,of_apply,Matrix.one_apply]
  by_cases he : X = Y
  · subst Y
    simp [letterOp]
  rw [ite_eq_right he]
  have hn : ∃ i, bit X i ≠ bit Y i := by
    by_contra! hh
    apply he
    ext i
    simpa [bit,decide_eq_decide] using hh i
  obtain ⟨i,hi⟩ := hn
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def restrictFrame (q : ℕ) (p : ℝ) (e : Signs N) : LayerOp N q :=
  (effect p e).submatrix Subtype.val Subtype.val

theorem restrictedMean (N q : ℕ) (p : ℝ) :
    ∑ e : Signs N, restrictFrame q p e = 1 := by
  ext X Y
  simpa only [Matrix.sum_apply,restrictFrame,submatrix_apply,Matrix.one_apply,Subtype.val_inj]
    using congrArg (fun M => M X.val Y.val) (frameMean p N)

theorem restrictPositive {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Signs N) :
    (restrictFrame q p e).PosSemidef :=
  ((framePositive hp e).smul (show (0:ℂ) ≤ atom N by unfold atom; positivity)).submatrix _

theorem frameDiagonal (p : ℝ) (e : Signs N) (X : Board N) :
    frame p e X X = (diagWeight (fun i b => localDiag p (e i) b) X:ℂ) := by
  rw [frame,of_apply, ← prod_sdiff (subset_univ X),mul_comm,diagWeight,
    Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_prod]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [site,bit,hi]
  · exact prod_congr rfl fun i hi => by simp [site,bit,(mem_sdiff.mp hi).2]

theorem frameTrace {p : ℝ} (hq : q ≤ N) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (he : (N:ℝ)*p = q) (e : Signs N) :
    (layerTrace q (frame p e)).re ≤ (N:ℝ)+1 := by
  have h := modalTrace hq hp he (fun i b => localDiag p (e i) b)
    (fun i b => le_trans (by norm_num) (localLower hp _ _))
    (fun i => by simp only [localDiag,↓reduceIte,Bool.false_eq_true]; ring)
  unfold layerTrace
  change ((∑ X : Slice N q, frame p e X.val X.val)/(N.choose q:ℂ)).re ≤ _
  simp only [frameDiagonal,← Complex.ofReal_sum,← Complex.ofReal_natCast,
    ← Complex.ofReal_div,Complex.ofReal_re]
  exact h

theorem restrictedTrace {p : ℝ} (hq : q ≤ N) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (he : (N:ℝ)*p = q) (e : Signs N) :
    (restrictFrame q p e).trace.re ≤ (N.choose q:ℝ)*(N+1)*atom N := by
  have h := frameTrace hq hp he e
  rw [layerTrace,← Complex.ofReal_natCast, Complex.div_ofReal_re,
    div_le_iff₀ (by exact_mod_cast Nat.choose_pos hq)] at h
  have eq : (restrictFrame q p e).trace = (atom N:ℂ)*layerSum N q (frame p e) := by
    change (∑ X : Slice N q, (atom N:ℂ)*frame p e X.val X.val) =
      (atom N:ℂ)*(∑ X : Slice N q, frame p e X.val X.val)
    rw [mul_sum]
  rw [eq, Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,
    mul_comm (atom N),mul_comm (N.choose q:ℝ)]
  exact mul_le_mul_of_nonneg_right h (by unfold atom; positivity)

end Perm86.P1
