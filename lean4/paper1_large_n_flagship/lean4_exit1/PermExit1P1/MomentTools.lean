module
public import PermExit1P1.RowBounds
public import PermExit1P1.Window

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {I Ω Γ : Type} [Fintype Ω] [Fintype Γ] {p B : ℝ}

def LBound (p B : ℝ) (f : Ω → ℂ) := FinMoment p B (fun w => ‖f w‖)

theorem boundSum (hp : 1 ≤ p) (s : Finset I) (f : I → Ω → ℂ) (b : I → ℝ)
    (h : ∀ i ∈ s, LBound p (b i) (f i)) :
    LBound p (∑ i ∈ s, b i) (fun w => ∑ i ∈ s, f i w) := by
  refine ⟨sum_nonneg fun i hi => (h i hi).1,fun _ => norm_nonneg _,?_⟩
  refine (sum_le_sum fun w _ => Real.rpow_le_rpow (norm_nonneg _)
    (norm_sum_le s (fun i => f i w)) (by linarith : 0 ≤ p)).trans ?_
  simp_rw [← sum_attach s]
  exact momentMinkowski hp (by positivity) (fun i : s => fun w => ‖f i.val w‖)
    (fun _ _ => norm_nonneg _) (fun i => b i.val) (fun i => (h i i.property).1)
    (fun i => (h i i.property).2.2)

theorem LBound.scale {f : Ω → ℂ} (h : LBound p B f) (a : ℂ) :
    LBound p (‖a‖*B) (fun w => a * f w) := by
  unfold LBound
  simp only [norm_mul]
  exact scalarMoment h (norm_nonneg _)

theorem LBound.inc {f : Ω → ℂ} (h : LBound p B f) (hp : 0 ≤ p) {b : ℝ} (hb : B ≤ b) :
    LBound p b f := FinMoment.weaken h hp hb

theorem LBound.add {f g : Ω → ℂ} {C : ℝ} (h : LBound p B f) (k : LBound p C g)
    (hp : 1 ≤ p) : LBound p (B+C) (fun w => f w + g w) := by
  have t := boundSum hp univ (fun i : Bool => if i then f else g)
    (fun i => if i then B else C) (by intro i _; cases i; exact k; exact h)
  simpa only [Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] using t

theorem LBound.const (p : ℝ) (a : ℂ) : LBound p ‖a‖ (fun _ : Ω => a) :=
  ⟨norm_nonneg _,fun _ => norm_nonneg _,by rw [sum_const,card_univ,nsmul_eq_mul]⟩

theorem LBound.permute [Nonempty Γ] (f : Ω → ℂ) (e : Γ → Equiv.Perm Ω) (hB : 0 ≤ B)
    (h : ∀ w, LBound p B (fun z => f (e z w))) : LBound p B f := by
  refine ⟨hB,fun _ => norm_nonneg _,?_⟩
  have t := sum_le_sum (s := univ) fun w _ => (h w).2.2
  rw [sum_comm] at t
  simp_rw [Equiv.sum_comp (e _) (fun w => ‖f w‖^p),sum_const,card_univ,nsmul_eq_mul] at t
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card Γ by exact_mod_cast Fintype.card_pos)
  exact t.trans (le_of_eq (by ring))

theorem LBound.lp {N : ℕ} {f : Signs N → ℂ} (h : LBound p B f) (hp : 0 < p) :
    signLp p f ≤ B := by
  unfold signLp
  rw [← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left h.2.2 (show 0 ≤ atom N by unfold atom; positivity)
  have ht := atomSum N
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at ht
  rw [← mul_assoc,ht,one_mul] at h1
  exact (Real.rpow_le_rpow (by unfold atom; positivity) h1 (by positivity : 0 ≤ 1/p)).trans
    (by rw [one_div,Real.rpow_rpow_inv h.1 hp.ne'])

end Perm86.P1
