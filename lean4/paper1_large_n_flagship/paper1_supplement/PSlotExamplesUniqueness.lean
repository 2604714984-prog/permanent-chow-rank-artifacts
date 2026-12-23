import PSlotExamples

/-! The upper-left two-by-two permanent exhausts the intersection. -/
noncomputable section
namespace Paper1.SlotExamples
open PermExit1 MvPolynomial Module Finset

universe u
variable (K : Type u) [Field K] [CharZero K]

private def condition : Two K →ₗ[K] K :=
  LinearMap.proj (R := K) (φ := fun _ : Pair => K) p01 +
    LinearMap.proj (R := K) (φ := fun _ : Pair => K) p23

/-- The relation is the only constraint on the physical image. -/
theorem corner_mem_iff (v : Two K) :
    v ∈ J_i (corner K) (by decide) ↔ v p01 + v p23 = 0 := by
  have inc : J_i (corner K) (by decide) ≤ LinearMap.ker (condition K) := by
    rintro _ ⟨q,hq,rfl⟩
    exact LinearMap.mem_ker.mpr (corner_relation K q hq)
  have small : LinearMap.ker (condition K) < ⊤ := by
    apply lt_of_le_of_ne le_top
    intro he
    have h : (fun _ : Pair => (1:K)) ∈ LinearMap.ker (condition K) := by rw [he]; trivial
    have h' : (1:K) + 1 = 0 := LinearMap.mem_ker.mp h
    norm_num at h'
  have hh := Submodule.finrank_lt_finrank_of_lt small
  rw [finrank_top,layer_finrank] at hh
  change finrank K (LinearMap.ker (condition K)) < 6 at hh
  have e := Submodule.eq_of_le_of_finrank_le inc (by rw [corner_dim]; exact Nat.le_of_lt_succ hh)
  rw [e]
  exact LinearMap.mem_ker

theorem corner_coefficients (c : Pair → K)
    (h : (∑ S, c S • pairWord (corner K) S) ∈ D2 (target K 4).val) :
    c = fun S => (if S = p01 then c p01 else 0) + (if S = p23 then c p01 else 0) := by
  have hz (v : Two K) (hv : v p01 + v p23 = 0) : ∑ S, c S * v S = 0 := by
    obtain ⟨q,hq,rfl⟩ := (corner_mem_iff K v).mpr hv
    rw [second_eq] at h
    obtain ⟨a,ha⟩ := h
    change act a.val (target K 4).val = _ at ha
    have e : act q.val (∑ S, c S • pairWord (corner K) S) = 0 := by
      rw [← ha,← act_mul,mul_comm,act_mul,(mem_Ann _ _ _).mp hq,map_zero]
    have e' := congrArg constantCoeff e
    simp only [map_sum,map_smul,constantCoeff_smul,smul_eq_mul,map_zero] at e'
    exact e'
  have ne : p01 ≠ p23 := by decide
  have he := hz (Pi.single p01 1 - Pi.single p23 1) (by simp [ne,ne.symm])
  simp only [Pi.sub_apply,Pi.single_apply,mul_sub,mul_ite,mul_one,mul_zero,
    sum_sub_distrib,Fintype.sum_ite_eq', sub_eq_zero] at he
  funext S
  by_cases a : S = p01
  · simp [a,ne]
  by_cases b : S = p23
  · simp [b,ne.symm,he]
  have z := hz (Pi.single S 1) (by simp [Ne.symm a,Ne.symm b])
  simpa [a,b,Pi.single_apply,mul_ite] using z

theorem corner_intersection :
    pairSpan (corner K) ⊓ D2 (target K 4).val = Submodule.span K {(squarePerm K).val} := by
  apply le_antisymm
  · intro p hp
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hp.1
    have h := corner_coefficients K c (by rw [hc]; exact hp.2)
    refine Submodule.mem_span_singleton.mpr ⟨c p01 * 2,?_⟩
    rw [← hc,mul_smul,← corner_identity,smul_add]
    conv_rhs => rw [h]
    simp [add_smul,ite_smul,sum_add_distrib]
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    refine ⟨?_,corner_board K⟩
    apply ((pairSpan (corner K)).smul_mem_iff (show (2:K) ≠ 0 by norm_num)).mp
    rw [← corner_identity]
    exact (pairSpan (corner K)).add_mem (Submodule.subset_span (Set.mem_range_self p01))
        (Submodule.subset_span (Set.mem_range_self p23))

theorem corner_intersection_dim :
    finrank K ↥(pairSpan (corner K) ⊓ D2 (target K 4).val) = 1 := by
  rw [corner_intersection]
  apply finrank_span_singleton
  intro h
  change X (0,0) * X (1,1) + X (0,1) * X (1,0) = (0 : Poly K 4) at h
  have he := congrArg (aeval (fun _ : Cell 4 => (1:K))) h
  norm_num at he

end Paper1.SlotExamples
