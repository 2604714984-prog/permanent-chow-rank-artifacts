module
public import PermExit1P1.SchattenFrame

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}

theorem unitaryMass (U : Matrix.unitaryGroup I ℂ) (d : I → ℂ) :
    schatten p (Unitary.conjStarAlgAut ℂ _ U (diagonal d)) =
      ((∑ i, ‖d i‖^p)/(Fintype.card I:ℝ))^(1/p) := by
  let V := Unitary.conjStarAlgAut ℂ _ U
  let A := V (diagonal d)
  let r (i) := ‖d i‖^2
  have he : Aᴴ*A = V (diagonal fun i => (r i:ℂ)) := by
    have hd : star (diagonal d) = diagonal (fun i => star (d i)) := by
      ext i j
      by_cases h : i = j <;> simp [h,Ne.symm]
    unfold A
    rw [← Matrix.star_eq_conjTranspose,← map_star,← map_mul,hd,diagonal_mul_diagonal]
    congr 2
    funext i
    simp [r,Complex.conj_mul']
  have h := (posSemidef_conjTranspose_mul_self A).1.roots_charpoly_eq_eigenvalues
  have hh : (Aᴴ*A).charpoly.roots =
      Multiset.map (fun i => (r i:ℂ)) univ.val := by
    rw [he]
    unfold V
    rw [Unitary.conjStarAlgAut_apply,charpoly_mul_comm,← Matrix.mul_assoc,
      Unitary.coe_star_mul_self,one_mul,charpoly_diagonal,Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  have hm := congrArg (fun s : Multiset ℂ => (s.map (fun z => z.re^(p/2))).sum) (h.symm.trans hh)
  change schatten p A = _
  unfold schatten
  congr 2
  change (∑ i, (sqEig A i)^(p/2)) = ∑ i, ‖d i‖^p
  have ht : (∑ i, (sqEig A i)^(p/2)) = ∑ i, (r i)^(p/2) := by
    simp only [Multiset.map_map,Function.comp_def,Complex.ofReal_re] at hm
    exact hm
  rw [ht]
  simp only [r,← Real.rpow_natCast_mul (norm_nonneg _),Nat.cast_ofNat,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem squareSchatten (A : Matrix I I ℂ) (h : A.IsHermitian) :
    schatten p (A^2) = schatten (2*p) A ^ 2 := by
  let d (i) := (h.eigenvalues i:ℂ)
  let U := h.eigenvectorUnitary
  have he : A = Unitary.conjStarAlgAut ℂ _ U (diagonal d) := h.spectral_theorem
  rw [he,← map_pow,diagonal_pow,unitaryMass,unitaryMass]
  simp only [Pi.pow_apply,norm_pow,← Real.rpow_natCast_mul (norm_nonneg _),Nat.cast_ofNat]
  rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,
    show 1/(2*p)*2 = 1/p by ring]

theorem cubicSchatten (A : Matrix I I ℂ) (h : A.IsHermitian)
    {K : ℝ} (hk : ‖A‖ ≤ K) (hp : 0 < p) :
    schatten p (A + A^2 + A^3) ≤ (1+K+K^2) * schatten p A := by
  let d (i) := (h.eigenvalues i:ℂ)
  let U := h.eigenvectorUnitary
  let V := Unitary.conjStarAlgAut ℂ _ U
  have he : A = V (diagonal d) := h.spectral_theorem
  have dk (i) : ‖d i‖ ≤ K := by
    have hu : ‖V (diagonal d)‖ = ‖diagonal d‖ := by
      unfold V
      rw [Unitary.conjStarAlgAut_apply]
      exact (CStarRing.norm_mul_coe_unitary (U.val * diagonal d) (star U)).trans
        (CStarRing.norm_coe_unitary_mul _ _)
    rw [he,hu,l2_opNorm_diagonal] at hk
    exact (norm_le_pi_norm d i).trans hk
  have hk' := (norm_nonneg A).trans hk
  let L := 1+K+K^2
  have hL : 0 ≤ L := by unfold L; positivity
  have hc (i) : ‖(d+d^2+d^3) i‖ ≤ L*‖d i‖ := by
    simp only [Pi.add_apply,Pi.pow_apply]
    refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
    rw [norm_pow,norm_pow,show ‖d i‖ + ‖d i‖^2 + ‖d i‖^3 =
      (1+‖d i‖+‖d i‖^2)*‖d i‖ by ring]
    unfold L
    gcongr <;> exact dk i
  rw [he,← map_pow,← map_pow,← map_add,← map_add,diagonal_pow,diagonal_pow,
    diagonal_add,diagonal_add]
  unfold V
  rw [unitaryMass,unitaryMass]
  have ht : ∑ i, ‖(d+d^2+d^3) i‖^p ≤ L^p * ∑ i, ‖d i‖^p := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => (rpow_le_rpow (norm_nonneg _) (hc i) hp.le).trans
      (Real.mul_rpow hL (norm_nonneg _)).le
  refine (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right ht (by positivity))
    (by positivity : 0 ≤ 1/p)).trans ?_
  rw [mul_div_assoc,Real.mul_rpow (by positivity) (by positivity),one_div,rpow_rpow_inv hL hp.ne']

end Perm86.P1
