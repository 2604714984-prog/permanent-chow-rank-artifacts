module

public import PermExit1P1.Tensors

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


variable {N u v : ℕ} {l : ℝ}

def contractive {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :=
  ∀ z, energy (M *ᵥ z) ≤ energy z

theorem tensorEnergy (e : GroupSigns N u) :
    energy (signTensor N u e) = (N:ℝ)^u := by
  have h (b : Bool) : |signR b| = 1 := by cases b <;> simp [signR]
  simp [energy,signTensor,norm_prod,h,Index]

def conditionalLp (l : ℝ) (M : Index N v → Matrix (Index N u) (Index N u) ℂ)
    (z : Index N u → ℂ) :=
  ((∑ e : GroupSigns N v, ∑ t : GroupSigns N u,
    ‖∑ r, signTensor N v e r * chaos (signTensor N u) (M r *ᵥ z) t‖^l) /
    ((Fintype.card (GroupSigns N v):ℝ)*Fintype.card (GroupSigns N u)))^(1/l)

theorem sliceMomentSigns (hl : 2 ≤ l)
    (M : Index N v → Matrix (Index N u) (Index N u) ℂ) (hm : ∀ r, contractive (M r))
    (z : Index N u → ℂ) :
    (∑ r, energy (M r *ᵥ z)) ≤ (N:ℝ)^v * energy z ∧
    conditionalLp l M z ≤ (4*√l)^(u+v) * (N:ℝ)^((v:ℝ)/2) * √(energy z) := by
  have e : ∑ r, energy (M r *ᵥ z) ≤ (N:ℝ)^v * energy z := by
    simpa [Index] using sum_le_sum (s := univ) (fun r _ => hm r z)
  refine ⟨e,?_⟩
  have h0 : 0 ≤ energy z := sum_nonneg fun _ _ => sq_nonneg _
  have hl' : 0 < l := by linarith
  have hN (d) : (0:ℝ) < Fintype.card (GroupSigns N d) := by
    exact_mod_cast Fintype.card_pos
  have h := productMoment hl (by unfold momentCost; positivity)
    (by unfold momentCost; positivity) (tensorMoment N v hl)
    (tensorMoment N u hl) (fun r => M r *ᵥ z)
  refine le_trans (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) e
      (by positivity)) (by unfold momentCost; positivity)))
        (mul_nonneg (hN v).le (hN u).le)) (by positivity : 0 ≤ 1/l)) ?_
  have he : momentCost N v l * momentCost N u l *
      ((N:ℝ)^v * energy z)^(l/2) /
      ((Fintype.card (GroupSigns N v):ℝ)*Fintype.card (GroupSigns N u)) =
      ((4*√l)^(u+v) * (N:ℝ)^((v:ℝ)/2) * √(energy z))^l := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
      Real.sqrt_eq_rpow (energy z),← Real.rpow_mul h0,
      ← Real.rpow_mul (Nat.cast_nonneg N), ← Real.rpow_natCast_mul (Nat.cast_nonneg N),
      ← Real.rpow_natCast_mul (by positivity : 0 ≤ 4*√l),mul_comm ((u+v:ℕ):ℝ) l,
      Real.rpow_mul_natCast (by positivity : 0 ≤ 4*√l), pow_add]
    unfold momentCost
    have h₁ := hN v
    have h₂ := hN u
    rw [show (1:ℝ)/2*l = l/2 by ring,show (v:ℝ)/2*l = v*(l/2) by ring]
    field_simp
  rw [he,one_div,Real.rpow_rpow_inv (by positivity) hl'.ne']

theorem sliceRightSigns (hl : 2 ≤ l)
    (M : Index N v → Matrix (Index N u) (Index N u) ℂ) (hm : ∀ r, contractive (M r))
    (e : GroupSigns N u) :
    conditionalLp l M (signTensor N u e) ≤
      (4*√l)^(u+v) * (N:ℝ)^((v:ℝ)/2) * (N:ℝ)^((u:ℝ)/2) := by
  have h := (sliceMomentSigns hl M hm (signTensor N u e)).2
  rw [tensorEnergy, Real.sqrt_eq_rpow ((N:ℝ)^u),← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    mul_one_div] at h
  exact h

end Perm86.P1
