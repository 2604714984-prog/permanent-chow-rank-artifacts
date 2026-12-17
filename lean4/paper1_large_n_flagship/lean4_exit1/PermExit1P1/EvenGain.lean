module
public import PermExit1P1.FactorScale

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j u v s : ℕ} {c : ℝ}

theorem deltaPos (j : ℕ) (hn : 0 < N) : 0 < delta N j := by unfold delta; positivity

theorem centerGap (hn : 0 < N) (hj : j ≤ N) :
    ‖(j:ℂ)/N - ((N-j:ℕ):ℂ)/N‖ ≤ 2*delta N j := by
  rw [← sub_div,norm_div,Complex.norm_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Nat.cast_sub hj,show (j:ℝ)-(N-j) = 2*(j-N/2) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    delta,← mul_div_assoc]
  gcongr; linarith

namespace SpectralData
variable (S : SpectralData N D j c)

theorem xNorm (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (hs : u+v ≤ D) :
    ‖S.xCoef u v‖*(N:ℝ)^D ≤ gainCost D c := by
  have hc := S.positive
  have hz := zeroCostNonneg D D
  have ha := basePos D hc
  have hu := S.factorNorm (m := N-j) (q := N-j) hs (by omega) (by omega) le_rfl (by omega)
  rw [xCoef,S.reflected]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le ..) (by positivity : 0 ≤ (N:ℝ)^D)).trans ?_
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,add_mul,gainCost,two_mul]
  refine (add_le_add hu (S.tNorm lo hi (Or.inl rfl) hs)).trans ?_
  exact le_add_of_nonneg_right (by positivity)

theorem evenGain (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (hs : u+v ≤ D)
    (hv : Even v) : ‖S.xCoef u v‖*(N:ℝ)^D ≤ gainCost D c * delta N j := by
  have hc := S.positive
  have hn : 0 < N := S.degree.1.trans S.degree.2
  have ht := S.positiveConstants.1
  have hz := zeroCostNonneg D D
  have ha := basePos D hc
  have hd := deltaPos j hn
  let x := (j:ℂ)/N
  let y := ((N-j:ℕ):ℂ)/N
  let a := S.factorAt (N-j) (N-j) (u+v)
  let b := S.factorAt j (j+D) (u+v)
  have hx := centerNorm (q := j) hn (by omega) lo
  have hy := centerNorm (q := N-j) hn (by omega) (by omega)
  have he : ‖(a*y^(u+v)-b*x^(u+v))*(S.total:ℂ)‖ ≤ 2*zeroCost D D/N := by
    rw [sub_mul,two_mul,add_div]
    refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans (add_le_add
      (S.factorApprox hs (by omega) (by omega) le_rfl (by omega)) ?_)
    rw [norm_sub_rev]
    exact S.factorApprox hs (by omega) (by omega) (by omega) (by omega)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at he
  have h1 : ‖a*y^(u+v)-b*x^(u+v)‖*(N:ℝ)^D ≤ 2*zeroCost D D/c * delta N j := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_assoc,mul_comm ((N:ℝ)^D)]
    refine (mul_le_mul_of_nonneg_left S.density (norm_nonneg _)).trans (he.trans ?_)
    rw [delta,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (by simp)) (by positivity)
  have h2 : ‖x^(u+v)-y^(u+v)‖ ≤ D*2*delta N j := by
    rw [mul_assoc]
    exact (centerPower x y hx.2 hy.2 _).trans
      (mul_le_mul (by exact_mod_cast hs) (centerGap hn (by omega)) (norm_nonneg _) (by positivity))
  have h3 : ‖b‖*(N:ℝ)^D ≤ baseCost D c := S.tNorm lo hi (Or.inl rfl) hs
  rw [xCoef,S.reflected,hv.neg_one_pow,one_mul]
  change ‖a-b‖*(N:ℝ)^D ≤ _
  refine (mul_le_mul_of_nonneg_right (clearCenter hy.1 hs) (by positivity : 0 ≤ (N:ℝ)^D)).trans ?_
  change 3^D * ‖(a-b)*y^(u+v)‖ * (N:ℝ)^D ≤ _
  rw [mul_assoc,show (a-b)*y^(u+v) = a*y^(u+v)-b*x^(u+v) + b*(x^(u+v)-y^(u+v)) by ring,
    gainCost,add_mul]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [mul_assoc,add_mul,mul_assoc (baseCost D c)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (norm_add_le ..) (by positivity : 0 ≤ (N:ℝ)^D)).trans ?_
  rw [add_mul,norm_mul,mul_right_comm ‖b‖]
  exact add_le_add h1 (mul_le_mul h3 h2 (norm_nonneg _) ha.le)

theorem zeroX : S.xCoef 0 0 * S.Q.trace = S.exchangeZero := by
  rw [xCoef,uCoef,tCoef,tFactor,uFactor,exchangeZero,S.zeroLetterEval,S.zeroLetterEval,S.trQ]
  simp only [pow_zero,one_mul,Nat.add_zero,Nat.sub_zero,div_eq_mul_inv]
  ring

end SpectralData

end Perm86.P1
