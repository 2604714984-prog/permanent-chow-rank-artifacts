module
public import PermExit1P1.TraceBounds
public import PermExit1P1.FeasibleData

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j : ℕ} {c w m : ℝ}

theorem windowWitness (hd : 1 ≤ D) (hw : 0 < w) (hm : 0 < m) (n₀ : ℕ) :
    ∃ n N j l : ℕ, n₀ ≤ n ∧ (n:ℝ)/2 ≤ N ∧ N ≤ 2*n ∧ j+D ≤ N ∧
      MomentWindow n N j D l w m ∧
      Nonempty (SpectralData N D j (1/(2^D*(D.factorial:ℝ)))) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (exp 5 + (2/m)^2)
  let J := k+n₀+D
  let M := 2*J
  have hJ : D ≤ J := by unfold J;omega
  have hM : k ≤ M := by unfold M J;omega
  have ht : exp 5 + (2/m)^2 < M := hk.trans_le (by exact_mod_cast hM)
  have he : exp 5 < M := lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) ht
  have hp := (exp_pos 5).trans he
  have hh := (lt_log_iff_exp_lt hp).mpr he
  have hs : 2 ≤ m*√M := by
    rw [← div_le_iff₀' hm]
    exact Real.le_sqrt_of_sq_le (by linarith [exp_pos 5])
  have hl := Nat.le_ceil (log M)
  have hl' : 4 < ⌈log M⌉₊ := by exact_mod_cast (by linarith : (4:ℝ) < ⌈log M⌉₊)
  have hj : (J:ℝ) = (M:ℝ)/2 := by unfold M;push_cast;ring
  have hr : J+D ≤ M := by unfold M;omega
  refine ⟨M,M,J,⌈log M⌉₊,by unfold M J;omega,by linarith,by omega,hr,
    ⟨by linarith,by omega,hr,?_,hl',hl,?_⟩,?_⟩
  · rw [hj,sub_self,abs_zero]
    positivity
  · have ht' := Nat.ceil_lt_add_one (by linarith : 0 ≤ log M)
    exact (show (⌈log M⌉₊:ℝ) ≤ 2*log M by linarith).trans
      (mul_le_mul_of_nonneg_right hs (by linarith))
  have hD := Nat.factorial_pos D
  exact (dataFeasible hd hr (by positivity)).mpr (middleDensity (by omega))

def orthogonalSpace (V : Space N j) : Space N j := (1-ortho V).mulVecLin.range

theorem orthogonalSpaceSpec (V : Space N j) (x : Slice N j → ℂ) :
    x ∈ orthogonalSpace V ↔ ∀ y ∈ V, star y ⬝ᵥ x = 0 := by
  obtain ⟨hp,hV⟩ := orthoSpec V
  have he (z) : star ((ortho V).mulVecLin z) ⬝ᵥ x = star z ⬝ᵥ (ortho V *ᵥ x) := by
    rw [mulVecLin_apply,star_mulVec,hp.1,← dotProduct_mulVec]
  rw [orthogonalSpace,← projectionComplement hp.2,LinearMap.mem_ker,mulVecLin_apply]
  constructor
  · intro h y hy
    obtain ⟨z,rfl⟩ := hV.ge hy
    rw [he,h,dotProduct_zero]
  intro h
  funext i
  have ht := h _ (hV.le (LinearMap.mem_range_self (ortho V).mulVecLin
    (Pi.single i (1:ℂ))))
  rw [he] at ht
  simpa [dotProduct,Pi.single_apply] using ht

theorem orthogonalMean (V : Space N j) :
    meanMix (ortho (orthogonalSpace V)) = meanMix (ortho V) := by
  have hp := (orthoSpec V).1
  rw [orthogonalSpace,orthoRange hp.compl,meanMixComplement hp.2 hp.1]

end Perm86.P1
