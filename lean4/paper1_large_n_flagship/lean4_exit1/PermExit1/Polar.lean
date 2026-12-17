module

public import PermExit1.Roots

/-! Ordinary polars and simultaneous annihilators in the same physical dual. -/
@[expose] public section
noncomputable section
namespace PermExit1

open MvPolynomial LinearMap Module

variable {K : Type*} [Field K] {n j : ℕ}

/-- Keep the target degree explicit, so no equality of truncated differences
is assumed without the guard. -/
def polarMap (F : Hom K n n) (j : ℕ) (hj : j ≤ n) : Op K n (n-j) →ₗ[K] Hom K n j :=
  ((act.flip F.val).domRestrict (opSpace K n (n-j))).codRestrict
    (homogeneousSubmodule (Cell n) K j) (fun a ↦ by
      have ha := act_homogeneous (Nat.sub_le n j) a F
      rw [Nat.sub_sub_self hj] at ha
      exact ha)

@[simp] theorem polarMap_val (F : Hom K n n) (j : ℕ) (hj : j ≤ n) (a : Op K n (n-j)) :
    (polarMap F j hj a).val = act a.val F.val := rfl

variable [CharZero K]

/-- The transpose of the actual homogeneous pairing, including all factorials. -/
def polarPair (K : Type*) [Field K] [CharZero K] (n j : ℕ) :
    Hom K n j ≃ₗ[K] Dual K (Op K n j) :=
  LinearEquiv.ofInjectiveOfFinrankEq actPair.flip (by
    rw [← ker_eq_bot, ker_eq_bot']
    intro p hp
    exact (act_detect p).mp (fun a ↦ DFunLike.congr_fun hp a)) Subspace.dual_finrank_eq.symm

theorem polarPair_apply (p : Hom K n j) (a : Op K n j) :
    polarPair K n j p a = constantCoeff (act a.val p.val) := rfl

theorem polar_single (F : Hom K n n) (j : ℕ) (hj : j ≤ n) :
    (range (polarMap F j hj)).map (polarPair K n j).toLinearMap =
      (Ann F j hj).dualAnnihilator := by
  obtain ⟨e, he⟩ := pair_perfect K n (n-j)
  have h : (polarPair K n j).toLinearMap.comp (polarMap F j hj) =
      ((diff hj).flip F).dualMap.comp e.toLinearMap := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    change polarPair K n j (polarMap F j hj a) b = (e a) (diff hj b F)
    rw [he, polarPair_apply, polarMap_val, diff_val, ← act_mul, ← act_mul, mul_comm]
  rw [← range_comp, h, range_comp, e.range, Submodule.map_top,
    range_dualMap_eq_dualAnnihilator_ker, Ann]

theorem mem_polar_iff (F : Hom K n n) (j : ℕ) (hj : j ≤ n) (p : Hom K n j) :
    p ∈ range (polarMap F j hj) ↔
      ∀ a ∈ Ann F j hj, constantCoeff (act a.val p.val) = 0 := by
  change _ ↔ ∀ a ∈ Ann F j hj, (polarPair K n j p) a = 0
  rw [← Submodule.mem_dualAnnihilator, ← polar_single, Submodule.mem_map_equiv,
    LinearEquiv.symm_apply_apply]

/-- Both identifications use exactly the same pairing, including an empty family. -/
theorem polarIdentification {ι : Type*} (L : ι → Parent K n) (E : Finset ι)
    (j : ℕ) (hj : j ≤ n) :
    (⨆ i ∈ E, range (polarMap (term (L i)) j hj)).map (polarPair K n j).toLinearMap =
      (IF L E j hj).dualAnnihilator ∧
    (range (polarMap (target K n) j hj)).map (polarPair K n j).toLinearMap =
      (IP K n j hj).dualAnnihilator := by
  refine ⟨?_, polar_single _ _ _⟩
  have hi : IF L E j hj = ⨅ i : E, Ann (term (L i.val)) j hj := by
    rw [iInf_subtype]
    rfl
  rw [hi, Subspace.dualAnnihilator_iInf_eq, iSup_subtype]
  simp only [Submodule.map_iSup, polar_single]

end PermExit1
