module

public import PermExit1P1.ExchangeMatrix

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N j : ℕ} {P : LayerOp N j} {l : ℝ}

def pairMass (P A : LayerOp N j) := (normalized (P * (Aᴴ*A))).re

theorem pairMassEq (hp : Projector P) (A : LayerOp N j) :
    pairMass P A = squareMass (A*P)/(N.choose j:ℝ) := by
  have h := squareTrace (A*P)
  rw [conjTranspose_mul,hp.1,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc,hp.2,Matrix.mul_assoc] at h
  rw [pairMass,normalized,h,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]

theorem pairMassPos (hp : Projector P) (A : LayerOp N j) : 0 ≤ pairMass P A := by
  rw [pairMassEq hp]
  unfold squareMass
  positivity

theorem eigenWeights (hp : Projector P) (hj : j ≤ N) (A : LayerOp N j) :
    ∃ w : Slice N j → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1/(N.choose j:ℝ)) ∧
      ∑ i, w i = densityOf P.mulVecLin.range ∧
      pairMass P A = ∑ i, w i * sqEig A i := by
  let L : ℝ := N.choose j
  have hL : 0 < L := by unfold L; exact_mod_cast Nat.choose_pos hj
  let h := posSemidef_conjTranspose_mul_self A
  let U := h.1.eigenvectorUnitary.val
  let B := Uᴴ*P*U
  have hu : U*Uᴴ = 1 := h.1.eigenvectorUnitary.property.2
  have hv : Uᴴ*U = 1 := h.1.eigenvectorUnitary.property.1
  have ha : B.PosSemidef := (projectPositive hp).conjTranspose_mul_mul_same _
  have hb : (1-B).PosSemidef := by
    have hc := (projectPositive hp.compl).conjTranspose_mul_mul_same U
    rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hv] at hc
  refine ⟨fun i => (B i i).re/L,fun i =>
    div_nonneg (Complex.nonneg_iff.mp ha.diag_nonneg).1 hL.le,fun i => ?_,?_,?_⟩
  · have he := hb.diag_nonneg (i := i)
    rw [Matrix.sub_apply,Matrix.one_apply_eq,sub_nonneg] at he
    exact div_le_div_of_nonneg_right (Complex.le_def.mp he).1 hL.le
  · have he : B.trace = P.trace := by unfold B;rw [trace_mul_cycle,hu,one_mul]
    rw [← Finset.sum_div,← show B.trace.re = ∑ i, (B i i).re from
      map_sum Complex.reCLM (fun i => B i i) _,he,projectionTrace hp.2,
      ← Complex.ofReal_natCast,Complex.ofReal_re]
    rfl
  · let d (i : Slice N j) := (sqEig A i:ℂ)
    have he : Aᴴ*A = U*diagonal d*Uᴴ := h.1.spectral_theorem
    have ht : (P*(Aᴴ*A)).trace = (B * diagonal d).trace := by
      rw [he,← Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
      simp only [Matrix.mul_assoc]
    rw [pairMass,normalized,ht,← Complex.ofReal_natCast,Complex.div_ofReal_re,Matrix.trace,
      show ∀ f : Slice N j → ℂ, (∑ i, f i).re = ∑ i, (f i).re from
        fun f => map_sum Complex.reCLM f _,Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp [diag_apply,mul_diagonal,d,Complex.mul_re,L,div_mul_eq_mul_div]

theorem pairBound (hp : Projector P) (hj : j ≤ N) (hl : 1 ≤ l) (A : LayerOp N j) :
    pairMass P A ≤ densityOf P.mulVecLin.range ^ (1-1/l) * schatten (2*l) A ^ 2 := by
  obtain ⟨w,hw,hu,he,hm⟩ := eigenWeights hp hj A
  have ha (i) : 0 ≤ sqEig A i := (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i
  have ht := weightedPower w (sqEig A) hw ha hl
  have hl' : 0 < l := by linarith
  rw [he,← hm] at ht
  have hv : 0 ≤ densityOf P.mulVecLin.range := by unfold densityOf; positivity
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold schatten
  rw [sliceCard,show 2*l/2 = l by ring,← Real.rpow_mul_natCast
    (div_nonneg (sum_nonneg fun i _ => rpow_nonneg (ha i) _) (by positivity)),
    Nat.cast_ofNat,show 1/(2*l)*2 = 1/l by ring]
  refine Real.rpow_le_rpow (sum_nonneg fun i _ =>
    mul_nonneg (hw _) (rpow_nonneg (ha _) _)) ?_ (by positivity)
  rw [Finset.sum_div]
  exact sum_le_sum fun i _ => by
    simpa only [mul_one,mul_assoc,div_eq_inv_mul] using
      mul_le_mul_of_nonneg_right (hu i) (Real.rpow_nonneg (ha i) l)

end Perm86.P1
