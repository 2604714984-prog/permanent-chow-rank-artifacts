module

public import PermExit1P1.ExchangeLoss

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {Ω : Type} [Fintype Ω] {l : ℝ}

theorem weightedPower (w f : Ω → ℝ) (hw : ∀ e, 0 ≤ w e) (hf : ∀ e, 0 ≤ f e)
    (hl : 1 ≤ l) :
    ∑ e, w e * f e ≤ (∑ e, w e)^(1-1/l) * (∑ e, w e * f e^l)^(1/l) := by
  let Z := ∑ e, w e
  have hz : 0 ≤ Z := sum_nonneg fun _ _ => hw _
  have hl' : 0 < l := by linarith
  rcases hz.eq_or_lt with h|h
  · have he (e) : w e = 0 := le_antisymm
      ((single_le_sum (f := w) (fun _ _ => hw _) (mem_univ e)).trans h.ge) (hw e)
    simp only [he,zero_mul,sum_const_zero]
    positivity
  have hn : ∑ e, Z⁻¹*w e = 1 := by rw [← Finset.mul_sum];exact inv_mul_cancel₀ h.ne'
  have hj := (convexOn_rpow hl).map_sum_le
    (fun i _ => mul_nonneg (inv_nonneg.mpr hz) (hw i)) hn (p := f) (fun i _ => hf i)
  simp only [smul_eq_mul,mul_assoc,← Finset.mul_sum] at hj
  have hh : 0 ≤ ∑ e, w e * f e ^ l :=
    sum_nonneg fun _ _ => mul_nonneg (hw _) (Real.rpow_nonneg (hf _) _)
  have ht : 0 ≤ Z⁻¹ * (∑ e, w e * f e) :=
    mul_nonneg (inv_nonneg.mpr hz) (sum_nonneg fun _ _ => mul_nonneg (hw _) (hf _))
  have hu := Real.rpow_le_rpow (Real.rpow_nonneg ht _) hj (by positivity : 0 ≤ 1/l)
  rw [Real.mul_rpow (inv_nonneg.mpr hz) hh,Real.inv_rpow hz,one_div,
    Real.rpow_rpow_inv ht hl'.ne',inv_mul_le_iff₀ h] at hu
  change _ ≤ Z^(1-1/l)*_
  rw [Real.rpow_sub h,Real.rpow_one,div_eq_mul_inv,mul_assoc,one_div]
  exact hu

theorem sumRoots (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hk : (0:ℝ) < Fintype.card Ω) :
    (∑ i, w i ^ t) ≤ (Fintype.card Ω:ℝ) * ((∑ i, w i)/Fintype.card Ω)^t := by
  let k : ℝ := Fintype.card Ω
  have hn : ∑ _ : Ω, k⁻¹ = 1 := by rw [sum_const,card_univ,nsmul_eq_mul];exact mul_inv_cancel₀ hk.ne'
  have hj := (convexOn_rpow (one_le_inv₀ ht |>.mpr hu)).map_sum_le
    (fun _ _ => inv_nonneg.mpr hk.le) hn (p := fun i => w i ^ t)
    (fun i _ => Real.rpow_nonneg (hw i) _)
  simp only [smul_eq_mul,Real.rpow_rpow_inv (hw _) ht.ne',← Finset.mul_sum] at hj
  have hh : 0 ≤ k⁻¹ * ∑ i, w i ^ t := mul_nonneg (inv_nonneg.mpr hk.le)
    (sum_nonneg fun _ _ => Real.rpow_nonneg (hw _) _)
  have e := Real.rpow_le_rpow (Real.rpow_nonneg hh _) hj ht.le
  rw [Real.rpow_inv_rpow hh ht.ne',inv_mul_le_iff₀ hk] at e
  rw [div_eq_inv_mul]
  exact e

end Perm86.P1
