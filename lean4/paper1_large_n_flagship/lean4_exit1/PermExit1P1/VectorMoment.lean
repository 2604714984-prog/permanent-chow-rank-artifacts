module
public import PermExit1P1.MomentTools

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N : ℕ} {l B C : ℝ} {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

theorem FinMoment.plus {f g h : Ω → ℝ} (hf : FinMoment l B f) (hg : FinMoment l C g)
    (hl : 1 ≤ l) (hh : ∀ e, 0 ≤ h e ∧ h e ≤ f e + g e) :
    FinMoment l (B+C) h := by
  refine ⟨add_nonneg hf.1 hg.1,fun e => (hh e).1,?_⟩
  have t := momentMinkowski hl (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))
    (fun b : Bool => if b then f else g)
    (by intro b e; cases b; exact hg.2.1 e; exact hf.2.1 e)
    (fun b => if b then B else C) (by intro b; cases b; exact hg.1; exact hf.1)
    (by intro b; cases b; exact hg.2.2; exact hf.2.2)
  simp only [Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at t
  exact (sum_le_sum fun e _ => Real.rpow_le_rpow (hh e).1 (hh e).2 (by linarith : 0 ≤ l)).trans t

theorem fourTriangle (x y : Fin N → ℂ) : fourNorm (x+y) ≤ fourNorm x + fourNorm y := by
  have h := Real.Lp_add_le_of_nonneg univ (f := fun i => ‖x i‖) (g := fun i => ‖y i‖)
    (by norm_num : (1:ℝ) ≤ 4) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
  simp only [Real.rpow_ofNat] at h
  refine le_trans ?_ h
  exact Real.rpow_le_rpow (by positivity) (sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x i) (y i)) 4) (by norm_num)

theorem fourScalar (a : ℂ) (x : Fin N → ℂ) :
    fourNorm (a • x) = ‖a‖ * fourNorm x := by
  simp only [fourNorm,Pi.smul_apply,norm_smul,mul_pow,← Finset.mul_sum]
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num

def VecBound (l B : ℝ) (G : Ω → Fin N → ℂ) :=
  (∀ i, FinMoment l (B*(4*√l)) (fun e => ‖G e i‖)) ∧
    FinMoment l (B*jointCost N l) (fun e => fourNorm (G e))

theorem VecBound.plus {G H : Ω → Fin N → ℂ} (g : VecBound l B G) (h : VecBound l C H)
    (hl : 1 ≤ l) : VecBound l (B+C) (fun e => G e + H e) := by
  unfold VecBound
  rw [add_mul,add_mul]
  exact ⟨fun i => (g.1 i).plus (h.1 i) hl (fun e =>
    ⟨norm_nonneg _,norm_add_le (G e i) (H e i)⟩),g.2.plus h.2 hl
    (fun e => ⟨by unfold fourNorm; positivity,fourTriangle _ _⟩)⟩

theorem VecBound.scale {G : Ω → Fin N → ℂ} (g : VecBound l B G) (a : ℂ) :
    VecBound l (‖a‖*B) (fun e => a • G e) := by
  simp only [VecBound,Pi.smul_apply,norm_smul,fourScalar,mul_assoc ‖a‖]
  exact ⟨fun i => scalarMoment (g.1 i) (norm_nonneg _),scalarMoment g.2 (norm_nonneg _)⟩

theorem FinMoment.lift {f : Ω → ℝ} (h : FinMoment l B f) {T : Type} [Fintype T]
    (E : T ≃ Γ × Ω) : FinMoment l B (fun e => f (E e).2) := by
  refine ⟨h.1,fun e => h.2.1 _,?_⟩
  rw [← E.symm.sum_comp,Fintype.sum_prod_type,Fintype.card_congr E,Fintype.card_prod]
  simp only [Equiv.apply_symm_apply,sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h.2.2 (Nat.cast_nonneg _)

theorem VecBound.lift {G : Ω → Fin N → ℂ} (g : VecBound l B G) {T : Type} [Fintype T]
    (E : T ≃ Γ × Ω) : VecBound l B (fun e => G (E e).2) :=
  ⟨fun i => (g.1 i).lift E,g.2.lift E⟩

end Perm86.P1
