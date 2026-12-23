import PCore
import PermExit1P3C.RunAndGrowth
import PermExit1.MergeSlots
import PermExit1.MergePlan

/-!
The one-height inequalities (38) and (39) for an arbitrary subset, with
the same grid lift and the same global slack throughout. The localization
and the final conversion below adapt the proof of
`PermExit1P3C.cross23_24` in RunAndGrowth.lean to a free subset variable.
The global identities are used directly from that theorem.
-/

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
noncomputable section
namespace Paper1
open PermExit1P3C Module
open scoped BigOperators
universe u v

variable {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}

/-- Both displayed conclusions of the one-height lemma. -/
def OneHeight (U : TRun K n ι L plan n3 slot dLift) (X : Finset ι) : Prop :=
    let ℓ₀ := endDeg n .ordArm
    let ℓ₁ := endDeg n .tagArm
    let d := endDim n
    0 ≤ U.sigma ∧
    (d : ℝ) * U.sigma ≥
      (U.Hsum X : ℝ) -
        (zRank (U.families .ordArm) X ℓ₀ (U.end_le .ordArm) : ℝ) -
        (kRank (U.families .tagArm) X ℓ₁ (U.end_le .tagArm) : ℝ) ∧
    (G n : ℝ) - (Fintype.card ι : ℝ) = U.Xi Finset.univ - U.sigma ∧
    - ((U.Kend X + U.Tloss X : ℕ) : ℝ) / (d : ℝ) - U.sigma ≤
      - (X.card : ℝ) + (cRank (U.families .ordArm) X ℓ₀ (U.end_le .ordArm) : ℝ) / (d : ℝ)

/-- No width, order, or other condition is imposed on `X`. -/
theorem central (U : TRun K n ι L plan n3 slot dLift) (X : Finset ι) :
    OneHeight U X := by
  set ℓ₀ := endDeg n .ordArm
  set ℓ₁ := endDeg n .tagArm
  set d := endDim n
  let a0 := ordinary K n ι L (by omega)
  let a1 := marked K n ι L n3 dLift
  have hsum : ℓ₀ + ℓ₁ = n := U.window.ends.2.2.1
  have hd_pos : 0 < d := U.window.mass.1
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hd_eq1 : d = Cbin n ℓ₁ := U.window.ends.2.2.2.2
  have hℓ1_bounds : 1 ≤ ℓ₁ ∧ ℓ₁ ≤ n := ⟨(U.he .tagArm).1, U.end_le .tagArm⟩
  obtain ⟨_,hd,hsigma_nn,_,hGm,_⟩ :=
    cross23_24 K n ι L plan n3 slot dLift U
  have hdsigma : (d : ℝ) * U.sigma =
      (U.Hsum Finset.univ : ℝ) + (d : ℝ) ^ 2 -
        (zRank a0 Finset.univ ℓ₀ (U.end_le .ordArm) : ℝ) -
        (zRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) : ℝ) := hd
  -- Pair the two images over the complement of X.
  have hlocal_X : (d : ℝ) * U.sigma ≥
      (U.Hsum X : ℝ) -
        (zRank a0 X ℓ₀ (U.end_le .ordArm) : ℝ) -
        (kRank a1 X ℓ₁ (U.end_le .tagArm) : ℝ) := by
    let E : Finset ι := Finset.univ \ X
    have hEX_disj : Disjoint E X := Finset.sdiff_disjoint
    have hEX_union : E ∪ X = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ X)
    let W1 : Submodule K (evalSpace K n a1.tagged ℓ₁) :=
      LinearMap.ker (evalMap a1 X ℓ₁ (U.end_le .tagArm)) ⊓
      LinearMap.ker (targetMap a1 ℓ₁ (U.end_le .tagArm))
    let B0E := slot.readEval a0 E ℓ₀ (U.end_le .ordArm)
    let B1E := slot.readEval a1 E ℓ₁ (U.end_le .tagArm)
    let AE := LinearMap.range B0E
    let DE := LinearMap.range (B1E.domRestrict W1)
    have hpair_zero : restrictPair (unweightedPairOn slot E ℓ₀ ℓ₁ hsum) AE DE = 0 := by
      apply LinearMap.ext
      rintro ⟨_, ⟨f, rfl⟩⟩
      ext ⟨_, ⟨⟨u, hu⟩, rfl⟩⟩
      change (unweightedPairOn slot E ℓ₀ ℓ₁ hsum (B0E f)) (B1E u) = 0
      rw [unweightedPairOn_eval]
      change ∑ i : ↥E,
          (act K n f.val.1 (act K n (a1.e i.1 ℓ₁ u).val.1 (term K n (L i.1)).1)).coeff (0 : Idx n) = 0
      rw [Finset.sum_coe_sort E
        (fun i => (act K n f.val.1 (act K n (a1.e i ℓ₁ u).val.1 (term K n (L i)).1)).coeff (0 : Idx n))]
      have hfull :
          ∑ i ∈ E, (act K n f.val.1 (act K n (a1.e i ℓ₁ u).val.1 (term K n (L i)).1)).coeff (0 : Idx n) =
          ∑ i ∈ (Finset.univ : Finset ι),
            (act K n f.val.1 (act K n (a1.e i ℓ₁ u).val.1 (term K n (L i)).1)).coeff (0 : Idx n) := by
        refine Finset.sum_subset (Finset.subset_univ E) (fun i _ hi => ?_)
        have hiX : i ∈ X := by
          simp only [E, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi
          exact hi
        have hu0 : act K n (a1.e i ℓ₁ u).val.1 (term K n (L i)).1 = 0 :=
          congrArg Subtype.val (congrFun hu.1 ⟨i, hiX⟩)
        rw [hu0, map_zero (act K n _)]
        change (0 : Poly K n).coeff 0 = 0
        simp
      rw [hfull, ← MvPolynomial.coeff_sum, ← map_sum,
        (recoverTag21 K n ι L n3 dLift ℓ₁ hℓ1_bounds u).2.1]
      have hP0 : act K n (a1.π ℓ₁ u).val.1 (target K n).1 = 0 := congrArg Subtype.val hu.2
      rw [hP0, map_zero (act K n _)]
      change (0 : Poly K n).coeff 0 = 0
      simp
    have hDE_dim : Module.finrank K DE + kRank a1 X ℓ₁ (U.end_le .tagArm) =
        kRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) := by
      let S := LinearMap.ker (targetMap a1 ℓ₁ (U.end_le .tagArm))
      have h1 := stepRank (evalMap a1 X ℓ₁ (U.end_le .tagArm)) S
      have h2 := stepRank B1E W1
      have h3 := stepRank (evalMap a1 Finset.univ ℓ₁ (U.end_le .tagArm)) S
      have hS_inf_X : S ⊓ LinearMap.ker (evalMap a1 X ℓ₁ (U.end_le .tagArm)) = W1 := inf_comm _ _
      have hW1_inf_E : W1 ⊓ LinearMap.ker B1E =
          S ⊓ LinearMap.ker (evalMap a1 Finset.univ ℓ₁ (U.end_le .tagArm)) := by
        rw [← slot.ker_evalMap_eq_ker_readEval a1 E ℓ₁ (U.end_le .tagArm)]
        ext u
        simp only [W1, S, Submodule.mem_inf, LinearMap.mem_ker, funext_iff]
        constructor
        · rintro ⟨⟨huX, huP⟩, huE⟩
          refine ⟨huP, fun ⟨i, _⟩ => ?_⟩
          have hi : i ∈ E ∪ X := by rw [hEX_union]; exact Finset.mem_univ i
          rcases Finset.mem_union.mp hi with hiE | hiX
          · exact huE ⟨i, hiE⟩
          · exact huX ⟨i, hiX⟩
        · rintro ⟨huP, huM⟩
          exact ⟨⟨fun ⟨i, _⟩ => huM ⟨i, Finset.mem_univ i⟩, huP⟩,
            fun ⟨i, _⟩ => huM ⟨i, Finset.mem_univ i⟩⟩
      rw [hS_inf_X] at h1
      rw [hW1_inf_E] at h2
      change _ = kRank a1 X ℓ₁ (U.end_le .tagArm) + _ at h1
      change _ = Module.finrank K DE + _ at h2
      change _ = kRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) + _ at h3
      omega
    have hprE := perfectRestrict (unweightedPairOn slot E ℓ₀ ℓ₁ hsum) AE DE
    rw [hpair_zero, LinearMap.range_zero, finrank_bot, add_zero] at hprE
    have hAE_dim : Module.finrank K AE = zRank a0 E ℓ₀ (U.end_le .ordArm) :=
      (slot.zRank_eq_readEval_finrank a0 E ℓ₀ (U.end_le .ordArm)).symm
    have hVE_dim : Module.finrank K ((i : ↥E) → slot.Qi i.1 ℓ₁) = U.Hsum E := by
      rw [Module.finrank_pi_fintype]
      unfold TRun.Hsum
      rw [Finset.sum_coe_sort E (fun i => Module.finrank K (slot.Qi i ℓ₁))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hc := slot.Htrue_complement i ℓ₀ (U.end_le .ordArm)
      have hsub : n - ℓ₀ = ℓ₁ := by omega
      rw [hsub] at hc
      exact hc
    rw [hAE_dim, hVE_dim] at hprE
    have hsub_z : zRank a0 Finset.univ ℓ₀ (U.end_le .ordArm) ≤
        zRank a0 E ℓ₀ (U.end_le .ordArm) + zRank a0 X ℓ₀ (U.end_le .ordArm) := by
      rw [← hEX_union]
      exact zRank_subadditive a0 E X ℓ₀ (U.end_le .ordArm)
    have hH_split : U.Hsum Finset.univ = U.Hsum E + U.Hsum X := by
      unfold TRun.Hsum
      rw [← hEX_union, Finset.sum_union hEX_disj]
    have hz1_eq : zRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) =
        kRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) + d ^ 2 := by
      have hkc := (contact_eq a1 Finset.univ ℓ₁ (U.end_le .tagArm)).1
      have hRc := slot.RRank_add_cRank_eq a1 Finset.univ ℓ₁ (U.end_le .tagArm) (U.end_surjective .tagArm)
      have hR0 : RRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) = 0 := U.end_recover_zero .tagArm
      rw [hR0, zero_add, ← hd_eq1] at hRc
      omega
    have hnat_ineq : U.Hsum X + zRank a0 Finset.univ ℓ₀ (U.end_le .ordArm) +
        zRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) ≤
        U.Hsum Finset.univ + d ^ 2 + zRank a0 X ℓ₀ (U.end_le .ordArm) +
          kRank a1 X ℓ₁ (U.end_le .tagArm) := by
      omega
    have hreal_ineq : (U.Hsum X : ℝ) + (zRank a0 Finset.univ ℓ₀ (U.end_le .ordArm) : ℝ) +
        (zRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) : ℝ) ≤
        (U.Hsum Finset.univ : ℝ) + (d : ℝ) ^ 2 +
          (zRank a0 X ℓ₀ (U.end_le .ordArm) : ℝ) +
          (kRank a1 X ℓ₁ (U.end_le .tagArm) : ℝ) := by exact_mod_cast hnat_ineq
    linarith
  -- The same slack controls the local budget.
  have hX_budget :
      - ((U.Kend X + U.Tloss X : ℕ) : ℝ) / (d : ℝ) - U.sigma ≤
        - (X.card : ℝ) + (cRank a0 X ℓ₀ (U.end_le .ordArm) : ℝ) / (d : ℝ) := by
    have hKend_X : U.Kend X =
        kRank a0 X ℓ₀ (U.end_le .ordArm) + kRank a1 X ℓ₁ (U.end_le .tagArm) := by
      unfold TRun.Kend; exact sum_armT _
    have hTloss_X : (U.Tloss X : ℝ) = (d : ℝ) * (X.card : ℝ) - (U.Hsum X : ℝ) := by
      have hle := U.Hsum_le_mul X
      have hnat : U.Tloss X + U.Hsum X = d * X.card := Nat.sub_add_cancel hle
      have hR : (U.Tloss X : ℝ) + (U.Hsum X : ℝ) = (d : ℝ) * (X.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hkc0 : zRank a0 X ℓ₀ (U.end_le .ordArm) =
        kRank a0 X ℓ₀ (U.end_le .ordArm) + cRank a0 X ℓ₀ (U.end_le .ordArm) :=
      ((contact_eq a0 X ℓ₀ (U.end_le .ordArm)).1).symm
    have hmul_ineq : (d : ℝ) * (- ((U.Kend X + U.Tloss X : ℕ) : ℝ) / (d : ℝ) - U.sigma) ≤
        (d : ℝ) * (- (X.card : ℝ) + (cRank a0 X ℓ₀ (U.end_le .ordArm) : ℝ) / (d : ℝ)) := by
      have hne : (d : ℝ) ≠ 0 := ne_of_gt hd_posR
      have hL : (d : ℝ) * (- ((U.Kend X + U.Tloss X : ℕ) : ℝ) / (d : ℝ) - U.sigma) =
          - ((U.Kend X : ℝ) + (U.Tloss X : ℝ)) - (d : ℝ) * U.sigma := by
        push_cast; field_simp [hne]
      have hR : (d : ℝ) * (- (X.card : ℝ) + (cRank a0 X ℓ₀ (U.end_le .ordArm) : ℝ) / (d : ℝ)) =
          - (d : ℝ) * (X.card : ℝ) + (cRank a0 X ℓ₀ (U.end_le .ordArm) : ℝ) := by
        field_simp [hne]
      rw [hL, hR, hTloss_X, hKend_X]
      rw [hkc0] at hlocal_X
      push_cast at hlocal_X ⊢
      linarith
    exact le_of_mul_le_mul_left hmul_ineq hd_posR
  exact ⟨hsigma_nn, hlocal_X, hGm, hX_budget⟩

/-- A physical cover of nonzero products supplies one lift valid
simultaneously for every subset. The slots are the original quotient slots. -/
theorem central_of_cover (L : ι → PermExit1.Parent K n)
    (hn : Perm86.TopLevel.N_T.{u} ≤ n)
    (nz : ∀ i, PermExit1.term (L i) ≠ 0)
    (cov : PermExit1.T0 L ((show 1 ≤ 3 by decide).trans (Perm86.TopLevel.N_T_spec.1.trans hn))) :
    ∃ lift : GridLift K n ι L, ∀ X : Finset ι,
      OneHeight (mkTRun K n ι L Perm86.Merge.actualPlan.{u}
        (Perm86.TopLevel.N_T_spec.1.trans hn)
        (Perm86.Merge.slots L ((show 2 ≤ 3 by decide).trans (Perm86.TopLevel.N_T_spec.1.trans hn)))
        lift (Perm86.TopLevel.N_T_spec.2 n hn)
        (fun i => (PermExit1.nonzeroProduct (L i)).mp (nz i))) X := by
  have h3 := Perm86.TopLevel.N_T_spec.1.trans hn
  obtain ⟨lift⟩ := chooseLift K n ι L h3 ((Perm86.Merge.cover_eq L _).mp cov)
  exact ⟨lift, fun X => central _ X⟩

end Paper1
