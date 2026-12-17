module
public import PermExit1P1.JointFourth
public import PermExit1P1.Noncomm
public import Mathlib.Analysis.CStarAlgebra.Matrix
@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {I : Type} [Fintype I] [DecidableEq I] {d N : ℕ}

theorem opUpper (M : Matrix I I ℂ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z, √(energy (M *ᵥ z)) ≤ C * √(energy z)) : ‖M‖ ≤ C := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro z
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact h z.ofLp

theorem opAction (M : Matrix I I ℂ) (x : I → ℂ) :
    √(energy (M *ᵥ x)) ≤ ‖M‖ * √(energy x) := by
  have h := M.l2_opNorm_mulVec ((EuclideanSpace.equiv I ℂ).symm x)
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2] at h
  exact h

theorem opContract (M : Matrix I I ℂ) : contractive M ↔ ‖M‖ ≤ 1 := by
  constructor
  · exact fun h => opUpper M zero_le_one (fun z => by rw [one_mul];exact sqrt_le_sqrt (h _))
  intro h z
  exact (Real.sqrt_le_sqrt_iff (energyNonneg _)).mp
    ((opAction M z).trans (mul_le_of_le_one_left (sqrt_nonneg _) h))

def dilation (M : Matrix I I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  fromBlocks 0 M Mᴴ 0

omit [DecidableEq I] in
theorem dilationContract (M : Matrix I I ℂ) (h : contractive M) : contractive (dilation M) := by
  intro x
  rw [dilation,fromBlocks_mulVec,zero_mulVec,zero_mulVec,zero_add,add_zero]
  unfold energy
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  rw [add_comm]
  exact add_le_add (adjContract M h (x ∘ Sum.inl)) (h (x ∘ Sum.inr))

theorem dilationNorm (M : Matrix I I ℂ) : ‖M‖ ≤ ‖dilation M‖ := by
  refine opUpper M (norm_nonneg _) fun z => ?_
  have he := opAction (dilation M) (Sum.elim 0 z)
  rw [dilation,fromBlocks_mulVec] at he
  rw [show Sum.elim (0 : I → ℂ) z ∘ Sum.inl = 0 from rfl,mulVec_zero] at he
  simpa [Function.comp_def,energy,Fintype.sum_sum_type,dilation] using he

omit [Fintype I] [DecidableEq I] in
theorem dilationSum (M : Fin N → Matrix I I ℂ) (e : Fin N → Bool) :
    dilation (randomSum M e) = randomSum (fun i => dilation (M i)) e := by
  ext a b
  cases a <;> cases b <;>
    simp [dilation,randomSum,Matrix.sum_apply,conjTranspose_apply,Matrix.smul_apply]

theorem hermitianMoment [Nonempty I] {M : Matrix I I ℂ} (h : M.IsHermitian)
    (he : Even d) : ‖M‖^d ≤ (M^d).trace.re := by
  let U := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  let f (i) := (h.eigenvalues i:ℂ)
  have eq : M = U (diagonal f) := h.spectral_theorem
  have hu : ‖U (diagonal f)‖ = ‖diagonal f‖ := by
    unfold U
    rw [Unitary.conjStarAlgAut_apply]
    exact (CStarRing.norm_mul_coe_unitary (h.eigenvectorUnitary.val * diagonal f)
      (star h.eigenvectorUnitary)).trans (CStarRing.norm_coe_unitary_mul _ _)
  rw [eq,hu,l2_opNorm_diagonal,← map_pow,diagonal_pow]
  unfold U
  rw [Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,trace_diagonal]
  obtain ⟨i,hi,hm⟩ := exists_max_image univ (fun i => ‖f i‖) univ_nonempty
  have h1 : ‖f‖ ≤ ‖f i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun j => hm j (mem_univ _))
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 d).trans ?_
  rw [show ∀ g : I → ℂ, (∑ j, g j).re = ∑ j, (g j).re from
    fun g => map_sum Complex.reCLM g _]
  simp only [Pi.pow_apply,f,← Complex.ofReal_pow,Complex.ofReal_re,Complex.norm_real,
    Real.norm_eq_abs,he.pow_abs]
  exact single_le_sum (f := fun j => (h.eigenvalues j)^d) (fun _ _ => he.pow_nonneg _) hi

end Perm86.P1
