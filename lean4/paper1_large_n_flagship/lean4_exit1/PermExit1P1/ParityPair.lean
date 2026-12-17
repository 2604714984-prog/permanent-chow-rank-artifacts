module
public import PermExit1P1.SliceChaos

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N u v : ℕ} {p : ℝ}

theorem parityBound (hp : 2 ≤ p) :
    MomentBound p ((Fintype.card (Bits N):ℝ)*(chaosScale u p)^p)
      (fun e (I : Slice N u) => paritySign e I) := by
  intro a
  have h := (sliceChaos hp a).2.2
  rw [Real.mul_rpow (by unfold chaosScale; positivity) (by positivity),
    Real.sqrt_eq_rpow (energy a),← Real.rpow_mul (energyNonneg a),
    show (1:ℝ)/2*p = p/2 by ring,← mul_assoc] at h
  exact h

def pairScale (u v : ℕ) (p : ℝ) (N : ℕ) :=
  chaosScale v p * chaosScale u p * ((4:ℝ)^v * 4^u * 4^u * (√N)^(u+v))

theorem parityPair (hp : 2 ≤ p) (M : Slice N v → LayerOp N u) (hm : ∀ R, contractive (M R))
    (r : Slice N v → ℂ) (x z : Slice N u → ℂ)
    (hr : ∀ R, ‖r R‖ ≤ 4^v) (hx : ∀ I, ‖x I‖ ≤ 4^u) (hz : ∀ J, ‖z J‖ ≤ 4^u) :
    LBound p (pairScale u v p N) (fun e : Bits N × Bits N =>
      ∑ R, paritySign e.1 R * ∑ I, paritySign e.2 I *
        (r R * x I * (M R *ᵥ z) I)) := by
  let a (R) (I) := r R * x I * (M R *ᵥ z) I
  have he : (∑ R, energy (a R)) ≤ (4^v * 4^u * 4^u * (√N)^(u+v))^2 := by
    have hc (d) : (Fintype.card (Slice N d):ℝ) ≤ (N:ℝ)^d := by
      rw [sliceCard]; exact_mod_cast Nat.choose_le_pow N d
    have hZ : energy z ≤ (N:ℝ)^u * (4^u)^2 := by
      refine (sum_le_sum fun J _ => pow_le_pow_left₀ (norm_nonneg _) (hz J) 2).trans ?_
      rw [sum_const,card_univ,nsmul_eq_mul]
      gcongr; exact hc _
    have hR (R) : energy (a R) ≤ (4^v * (4:ℝ)^u)^2 * (N^u * (4^u)^2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hm R z).trans hZ) (by positivity))
      unfold energy a
      rw [Finset.mul_sum]
      refine sum_le_sum fun I _ => ?_
      rw [norm_mul,norm_mul,mul_pow (‖r R‖ * ‖x I‖)]
      gcongr <;> first | exact hr _ | exact hx _
    refine (sum_le_sum fun R _ => hR R).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hc v) (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow _ ((√N)^(u+v)),← pow_mul (√N),mul_comm (u+v),pow_mul,sq_sqrt (by positivity),pow_add]
    ring
  have h := productMoment hp (by unfold chaosScale; positivity)
    (by unfold chaosScale; positivity) (parityBound hp) (parityBound hp) a
  refine ⟨by unfold pairScale chaosScale; positivity,fun _ => norm_nonneg _,?_⟩
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (sum_nonneg fun _ _ => energyNonneg _) he (by linarith : 0 ≤ p/2))
      (by unfold chaosScale; positivity)).trans (le_of_eq ?_))
  rw [← Real.rpow_natCast_mul (by positivity),Nat.cast_ofNat,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),pairScale,
    Real.mul_rpow (by unfold chaosScale; positivity : 0 ≤ chaosScale v p*chaosScale u p)
      (by positivity), Real.mul_rpow (by unfold chaosScale; positivity : 0 ≤ chaosScale v p)
      (by unfold chaosScale; positivity)]
  ring

end Perm86.P1
