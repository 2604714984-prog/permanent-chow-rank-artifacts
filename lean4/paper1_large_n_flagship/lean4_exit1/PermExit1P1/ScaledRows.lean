module
public import PermExit1P1.RandomNorm

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N n : ℕ} {l : ℝ}

def rowLp (l : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :=
  FinMoment l (4*√l) (fun e => ‖(A *ᵥ signsVector e) i‖)

theorem singleFourth (hl : 2 ≤ l) (M : Matrix (Fin N) (Fin N) ℂ) (hm : contractive M)
    (i : Fin N) : rowLp l M i := by
  let z : Fin N → ℂ := Pi.single i 1
  have h : energy z = 1 := by
    unfold energy z
    rw [sum_eq_single i]
    · simp
    · intro j _ he; simp [he]
    · simp
  have e (x : Fin N → ℂ) : star z ⬝ᵥ x = x i := by
    unfold z dotProduct
    rw [sum_eq_single i]
    · simp
    · intro j _ he; simp [he]
    · simp
  refine ⟨by positivity,fun _ => norm_nonneg _,?_⟩
  simpa only [e,one_rpow,mul_one] using linearRow hl M hm z h.le

def normalizedMatrix (M : Matrix (Fin N) (Fin N) ℂ) := ((‖M‖:ℂ)⁻¹) • M

theorem matrixScaling (M : Matrix (Fin N) (Fin N) ℂ) :
    contractive (normalizedMatrix M) ∧ (‖M‖:ℂ) • normalizedMatrix M = M := by
  rw [opContract]
  unfold normalizedMatrix
  by_cases h : M = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    inv_mul_cancel₀ hp.ne',smul_smul,mul_inv_cancel₀ (by exact_mod_cast hp.ne'),one_smul]
  exact ⟨le_rfl,rfl⟩

theorem fourScale (a : ℝ) (ha : 0 ≤ a) (x : Fin N → ℂ) :
    fourNorm ((a:ℂ) • x) = a * fourNorm x := by
  simp only [fourNorm,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,
    mul_pow,← Finset.mul_sum]
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul ha]
  norm_num

theorem scalarMoment {Ω : Type} [Fintype Ω] {C a : ℝ} {f : Ω → ℝ}
    (h : FinMoment l C f) (ha : 0 ≤ a) : FinMoment l (a*C) (fun w => a*f w) := by
  refine ⟨mul_nonneg ha h.1,fun _ => mul_nonneg ha (h.2.1 _),?_⟩
  simp only [Real.mul_rpow ha (h.2.1 _),Real.mul_rpow ha h.1,← Finset.mul_sum]
  rw [mul_left_comm (Fintype.card Ω:ℝ)]
  exact mul_le_mul_of_nonneg_left h.2.2 (by positivity)

theorem integrateMoment {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {C B : ℝ}
    {g : Ω → ℝ} (h : FinMoment l C g) (hb : 0 ≤ B)
    {f : Ω × Γ → ℝ} (hf : ∀ i, FinMoment l (g i*B) (fun j => f (i,j))) :
    FinMoment l (C*B) f := by
  refine ⟨mul_nonneg h.1 hb,fun ⟨i,j⟩ => (hf i).2.1 j,?_⟩
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => (hf i).2.2).trans ?_
  simp only [Real.mul_rpow (h.2.1 _) hb,Real.mul_rpow h.1 hb,← Finset.mul_sum,
    ← Finset.sum_mul,Fintype.card_prod,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.2.2
    (by positivity : 0 ≤ B^l)) (Nat.cast_nonneg _)).trans ?_
  exact le_of_eq (by ring)

theorem rowEstimates {Ω : Type} [Fintype Ω] {B : ℝ}
    (hl : 4 ≤ l) (A : Ω → Matrix (Fin N) (Fin N) ℂ)
    (ha : FinMoment l B (fun r => ‖A r‖)) :
    (∀ i, FinMoment l (B*(4*√l)) (fun e : Ω × (Fin N → Bool) =>
      ‖(A e.1 *ᵥ signsVector e.2) i‖)) ∧
    FinMoment l (B*jointCost N l) (fun e : Ω × (Fin N → Bool) =>
      fourNorm (A e.1 *ᵥ signsVector e.2)) := by
  constructor
  · intro i
    refine integrateMoment ha (by positivity) fun w => ?_
    have h := scalarMoment (singleFourth (by linarith : 2 ≤ l) _
      (matrixScaling (A w)).1 i) (norm_nonneg (A w))
    have eq (z : Fin N → ℂ) : ‖(A w *ᵥ z) i‖ = ‖A w‖ * ‖(normalizedMatrix (A w) *ᵥ z) i‖ := by
      nth_rw 1 [← (matrixScaling (A w)).2]
      rw [smul_mulVec,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
    simp only [eq]
    exact h
  refine integrateMoment ha (by unfold jointCost;positivity) fun w => ?_
  have h := scalarMoment (jointFourth hl _ (matrixScaling (A w)).1) (norm_nonneg (A w))
  have eq (z : Fin N → ℂ) :
      fourNorm (A w *ᵥ z) = ‖A w‖ * fourNorm (normalizedMatrix (A w) *ᵥ z) := by
    nth_rw 1 [← (matrixScaling (A w)).2]
    rw [smul_mulVec,fourScale _ (norm_nonneg _)]
  simp only [eq]
  exact h

end Perm86.P1
