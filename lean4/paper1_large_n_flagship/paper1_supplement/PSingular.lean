import Mathlib.Analysis.InnerProductSpace.NormDet

/-! Singular values of a map and its restriction. The extremal subspace
is spanned by its first k right singular vectors, including multiplicities. -/
noncomputable section
namespace Paper1.Schatten
open Finset Module LinearMap
open scoped InnerProductSpace
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

abbrev rightBasis (T : E →ₗ[ℂ] F) :=
  T.isSymmetric_adjoint_comp_self.eigenvectorBasis (n := finrank ℂ E) rfl

theorem eigen (T : E →ₗ[ℂ] F) (i : Fin (finrank ℂ E)) :
    adjoint T (T (rightBasis T i)) = ((T.singularValues i ^ 2 : ℝ) : ℂ) • rightBasis T i := by
  rw [T.sq_singularValues_fin rfl]
  have h := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i
  rw [LinearMap.comp_apply] at h
  simpa only [rightBasis,RCLike.ofReal_eq_complex_ofReal] using h

theorem energy (T : E →ₗ[ℂ] F) (x : E) :
    ‖T x‖^2 = ∑ i : Fin (finrank ℂ E), T.singularValues i ^ 2 *
      ‖inner ℂ (rightBasis T i) x‖^2 := by
  have a := (rightBasis T).sum_inner_mul_inner x (adjoint T (T x))
  rw [adjoint_inner_right,inner_self_eq_norm_sq_to_K] at a
  change _ = (‖T x‖ : ℂ)^2 at a
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← a,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [adjoint_inner_right,← adjoint_inner_left,eigen,inner_smul_left,Complex.conj_ofReal,
      ← inner_conj_symm (rightBasis T i) x,mul_left_comm,RCLike.mul_conj]
  simp
  exact Or.inl (by rw [norm_inner_symm])

def leading (T : E →ₗ[ℂ] F) {k : ℕ} (hk : k ≤ finrank ℂ E) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun i : Fin k => rightBasis T (i.castLE hk))

theorem leading_dim (T : E →ₗ[ℂ] F) {k : ℕ} (hk : k ≤ finrank ℂ E) :
    finrank ℂ (leading T hk) = k := by
  have h : Function.Injective (Fin.castLE hk) := fun _ _ e => Fin.ext (congrArg (@Fin.val (finrank ℂ E)) e)
  exact (finrank_span_eq_card ((rightBasis T).orthonormal.linearIndependent.comp _ h)).trans
    (Fintype.card_fin _)

theorem leading_le (T : E →ₗ[ℂ] F) {l k : ℕ} (hl : l ≤ finrank ℂ E) (hk : k ≤ finrank ℂ E)
    (h : l ≤ k) : leading T hl ≤ leading T hk := by
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.castLE h,rfl⟩

theorem leading_lb (T : E →ₗ[ℂ] F) {k : ℕ} (hk : k+1 ≤ finrank ℂ E) (x : leading T hk) :
    T.singularValues k ^ 2 * ‖x‖^2 ≤ ‖T x‖^2 := by
  change T.singularValues k ^ 2 * ‖x.val‖^2 ≤ _
  rw [energy,← (rightBasis T).sum_sq_norm_inner_right x.val,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases h : i.val ≤ k
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone h) 2) (sq_nonneg _)
  have z : inner ℂ (rightBasis T i) x.val = 0 := by
    change x.val ∈ LinearMap.ker (innerₛₗ ℂ (rightBasis T i))
    refine (show leading T hk ≤ LinearMap.ker (innerₛₗ ℂ (rightBasis T i)) from
      Submodule.span_le.mpr ?_) x.property
    rintro _ ⟨j,rfl⟩
    exact (rightBasis T).orthonormal.2 (show i ≠ j.castLE hk from
      fun e => h (by rw [e]; exact Nat.le_of_lt_succ j.isLt))
  simp [z]

theorem minmax (T : E →ₗ[ℂ] F) (u : G →ₗ[ℂ] E) (hu : ∀ x, ‖u x‖ = ‖x‖)
    {k : ℕ} (hk : k < finrank ℂ G) (he : k < finrank ℂ E)
    {c : ℝ} (hc : ∀ x : G, c^2 * ‖x‖^2 ≤ ‖T (u x)‖^2) : c ≤ T.singularValues k := by
  let f : G →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun i =>
    (innerₛₗ ℂ (rightBasis T (i.castLE (le_of_lt he)))).comp u
  have ne : f.ker ≠ ⊥ := ker_ne_bot_of_finrank_lt (by simpa using hk)
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have z : f x = 0 := hx
  have hi : ‖T (u x)‖^2 ≤ T.singularValues k ^ 2 * ‖u x‖^2 := by
    rw [energy,← (rightBasis T).sum_sq_norm_inner_right (u x),mul_sum]
    apply sum_le_sum
    intro i _
    by_cases h : k ≤ i.val
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone h) 2) (sq_nonneg _)
    have g : inner ℂ (rightBasis T i) (u x) = 0 := congrFun z ⟨i.val,by omega⟩
    simp [g]
  rw [hu] at hi
  exact le_of_sq_le_sq (le_of_mul_le_mul_right ((hc x).trans hi)
    (sq_pos_of_pos (norm_pos_iff.mpr nz))) (T.singularValues_nonneg _)

end Paper1.Schatten
