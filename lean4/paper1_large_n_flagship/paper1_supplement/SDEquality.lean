import PermExit1P3C.Assembly

/-! Lemma 76. Specialize the calculation in PermExit1P3C.handoffT
to a supplied run, retaining its exact D and H, its three empty classes
and its vanishing costs. This exposes the witnesses that are local
to the proof of handoffT in the archived library. -/

noncomputable section
namespace Paper1
open PermExit1P3C Module
open scoped BigOperators
universe u v
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 1800

theorem equality_data {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {dLift : GridLift K n ι L} {slot : SlotHooks K n ι L (by omega)}
    (hooks : GrowthAndMarkHooks K n ι L (by omega) plan slot)
    (U : TRun K n ι L plan n3 slot dLift) (len : Fintype.card ι = G n) :
    U.X = ∅ ∧ U.S0 = ∅ ∧ U.V = ∅ ∧ D_early U = 0 ∧ D_start U = 0 ∧ U.E_tr = 0 ∧
    (∀ i, i ∈ U.D ↔ slot.FullAt (L i)) ∧ Disjoint U.D U.H ∧ U.D ∪ U.H = Finset.univ ∧
    RRank (ordinary K n ι L (by omega)) U.D (lastSrc n .ordArm) (U.last_le .ordArm) = 0 ∧
    FirstEq K n ι L (by omega) U.D (endDeg n .ordArm % 2) (by omega) ∧
    kRank (ordinary K n ι L (by omega)) Finset.univ (headDeg n .ordArm) (U.head_le .ordArm) =
      kRank (ordinary K n ι L (by omega)) U.D (headDeg n .ordArm) (U.head_le .ordArm) := by
  have num := U.num
  have hnz := U.nz
  -- Shared vanishing lemma for any `TRun` at equal length `|ι| = G n`
  have hvanish : ∀ (V : TRun K n ι L plan n3 slot dLift),
      V.X = ∅ ∧ V.S0 = ∅ ∧ V.V = ∅ ∧ D_early V = 0 ∧ D_start V = 0 ∧ V.E_tr = 0 := by
    intro V
    have hbud := budget28 K n ι L plan n3 slot dLift hooks V
    have hgaps := gaps25 K n ι L plan n3 slot dLift hooks V
    rw [len, sub_self] at hbud
    have hX_coef : 0 < 1 - (2 : ℝ) ^ (-(n : ℝ) / 20000) := by
      have hlt : (2 : ℝ) ^ (-(n : ℝ) / 20000) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n3
          linarith)
      rw [Real.rpow_zero] at hlt
      linarith
    have hkappa_coef : 0 < 1 - 2 * (n : ℝ) ^ (-(4 : ℝ)) := by
      have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n3
      have hpow : (n : ℝ) ^ (-(4 : ℝ)) = ((n : ℝ) ^ (4 : ℕ))⁻¹ := by
        rw [Real.rpow_neg (Nat.cast_nonneg n), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      rw [hpow, inv_eq_one_div]
      have h81 : (81 : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
        have h4 : (3 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hn_ge3 4
        norm_num at h4
        exact h4
      have hle : 2 * (1 / (n : ℝ) ^ (4 : ℕ)) ≤ 2 / 81 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hE_nn : 0 ≤ V.E_tr := by
      have hL_nn : 0 ≤ V.LambdaArm .ordArm + V.LambdaArm .tagArm := by
        unfold TRun.LambdaArm; positivity
      exact le_trans (mul_nonneg (le_of_lt (Real.exp_pos _)) hL_nn) hgaps.2.1
    have hDe_nn : 0 ≤ D_early V := D_early_nonneg V
    have hDs_nn : 0 ≤ D_start V := D_start_nonneg V
    have hX_nn : 0 ≤ (1 - (2 : ℝ) ^ (-(n : ℝ) / 20000)) * (V.X.card : ℝ) :=
      mul_nonneg (le_of_lt hX_coef) (Nat.cast_nonneg _)
    have hS0_nn : 0 ≤ (V.S0.card : ℝ) / 2 := by positivity
    have hV_nn : 0 ≤ (V.V.card : ℝ) / 4 := by positivity
    have hkap_nn : 0 ≤ (1 - 2 * (n : ℝ) ^ (-(4 : ℝ))) *
        (((V.kappaArm .ordArm + V.kappaArm .tagArm : ℕ) : ℝ) / (endDim n : ℝ)) :=
      mul_nonneg (le_of_lt hkappa_coef) (by positivity)
    have hX0R : (1 - (2 : ℝ) ^ (-(n : ℝ) / 20000)) * (V.X.card : ℝ) = 0 := by linarith
    have hXcard : V.X.card = 0 := by
      have : (V.X.card : ℝ) = 0 := (mul_eq_zero.mp hX0R).resolve_left (ne_of_gt hX_coef)
      exact_mod_cast this
    have hS0card : V.S0.card = 0 := by
      have : (V.S0.card : ℝ) = 0 := by linarith
      exact_mod_cast this
    have hVcard : V.V.card = 0 := by
      have : (V.V.card : ℝ) = 0 := by linarith
      exact_mod_cast this
    exact ⟨Finset.card_eq_zero.mp hXcard, Finset.card_eq_zero.mp hS0card,
      Finset.card_eq_zero.mp hVcard, by linarith, by linarith, by linarith⟩
  obtain ⟨hX_e, hS0_e, hV_e, hDe_0, hDs_0, hE_0⟩ := hvanish U
  have hD1_eq : U.D1 = U.D := by unfold TRun.D1; rw [hX_e, Finset.empty_union]
  have hA1_eq : U.A1 = Finset.univ := by
    have hu := U.Cset_union_V
    unfold TRun.Cset at hu
    rw [hS0_e, hV_e, Finset.union_empty, Finset.union_empty] at hu
    exact hu
  have hq0 : U.qArm .ordArm = 0 := by unfold TRun.qArm; rw [hA1_eq, Nat.sub_self]
  -- 1. `R^0_{p₀}(D) = 0` from `E_tr = 0` and `gaps25`
  have hR0 : RRank (ordinary K n ι L (by omega)) U.D (lastSrc n .ordArm) (lastSrc_le_n n n3 .ordArm) = 0 := by
    have hgaps := gaps25 K n ι L plan n3 slot dLift hooks U
    have hL0_nn : 0 ≤ U.LambdaArm .ordArm := by unfold TRun.LambdaArm; positivity
    have hL1_nn : 0 ≤ U.LambdaArm .tagArm := by unfold TRun.LambdaArm; positivity
    have hE := hgaps.2.1
    rw [hE_0] at hE
    have hsum_le : U.LambdaArm .ordArm + U.LambdaArm .tagArm ≤ 0 :=
      nonpos_of_mul_nonpos_right hE (Real.exp_pos _)
    have hL0_zero : U.LambdaArm .ordArm = 0 := by linarith
    have hgap0 := hgaps.2.2.1 .ordArm
    rw [hD1_eq, hL0_zero, hq0] at hgap0
    simp only [Nat.cast_zero, zero_div, add_zero, mul_zero] at hgap0
    have hd_pos : (0 : ℝ) < (endDim n : ℝ) := by exact_mod_cast U.window.mass.1
    have hR_le0 : (RRank (U.families .ordArm) U.D (lastSrc n .ordArm) (U.last_le .ordArm) : ℝ) ≤ 0 :=
      (div_nonpos_iff.mp hgap0).resolve_left (fun h => not_lt_of_ge h.2 hd_pos) |>.1
    have hR_nat : RRank (U.families .ordArm) U.D (lastSrc n .ordArm) (U.last_le .ordArm) = 0 := by
      have : (RRank (U.families .ordArm) U.D (lastSrc n .ordArm) (U.last_le .ordArm) : ℝ) = 0 :=
        le_antisymm hR_le0 (Nat.cast_nonneg _)
      exact_mod_cast this
    exact hR_nat
  -- 2. `k^0_{s₀}(M) = k^0_{s₀}(D)` from `D_start U = 0`
  have hk_start :
      kRank (ordinary K n ι L (by omega)) Finset.univ (headDeg n .ordArm) (headDeg_le_n n n3 .ordArm) =
      kRank (ordinary K n ι L (by omega)) U.D (headDeg n .ordArm) (headDeg_le_n n n3 .ordArm) := by
    have hterm_nn : ∀ α : ArmT,
        0 ≤ ((kRank (U.families α) U.A1 (headDeg n α) (U.head_le α) : ℝ) -
          (kRank (U.families α) U.D1 (headDeg n α) (U.head_le α) : ℝ)) /
          (Cbin n (headDeg n α) : ℝ) := fun α => by
      have hm : kRank (U.families α) U.D1 (headDeg n α) (U.head_le α) ≤
          kRank (U.families α) U.A1 (headDeg n α) (U.head_le α) :=
        (ranks_mono (U.families α) (Finset.subset_union_left (s₁ := U.D1) (s₂ := U.H))
          (headDeg n α) (U.head_le α)).2.1
      have hmR : (kRank (U.families α) U.D1 (headDeg n α) (U.head_le α) : ℝ) ≤
          (kRank (U.families α) U.A1 (headDeg n α) (U.head_le α) : ℝ) := by exact_mod_cast hm
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    unfold D_start at hDs_0
    rw [sum_armT] at hDs_0
    have h0_zero : ((kRank (U.families .ordArm) U.A1 (headDeg n .ordArm) (U.head_le .ordArm) : ℝ) -
        (kRank (U.families .ordArm) U.D1 (headDeg n .ordArm) (U.head_le .ordArm) : ℝ)) /
        (Cbin n (headDeg n .ordArm) : ℝ) = 0 := by
      linarith [hterm_nn .ordArm, hterm_nn .tagArm]
    have hCs_pos : (0 : ℝ) < (Cbin n (headDeg n .ordArm) : ℝ) := by
      exact_mod_cast Nat.choose_pos (U.head_le .ordArm)
    have hnum0 : (kRank (U.families .ordArm) U.A1 (headDeg n .ordArm) (U.head_le .ordArm) : ℝ) -
        (kRank (U.families .ordArm) U.D1 (headDeg n .ordArm) (U.head_le .ordArm) : ℝ) = 0 :=
      (div_eq_zero_iff.mp h0_zero).resolve_right (ne_of_gt hCs_pos)
    have heqR : (kRank (U.families .ordArm) Finset.univ (headDeg n .ordArm) (U.head_le .ordArm) : ℝ) =
        (kRank (U.families .ordArm) U.D (headDeg n .ordArm) (U.head_le .ordArm) : ℝ) := by
      rw [hA1_eq, hD1_eq] at hnum0
      linarith
    exact_mod_cast heqR
  -- 3. `FirstEq K n ι L _ U.D (endDeg n .ordArm % 2) _` across every `τ : Fin U.D.card ≃ ↥U.D`
  have hfirst : FirstEq K n ι L (by omega) U.D (endDeg n .ordArm % 2) (by omega) := by
    intro τ t
    obtain ⟨Uτ, hUτ_D, hUτ_ord⟩ :=
      mkTRunWithDEnum K n ι L plan n3 slot dLift num hnz U.D U.mem_D τ
    have hDe0 : D_early Uτ = 0 := (hvanish Uτ).2.2.2.1
    set j₀ := endDeg n .ordArm % 2
    have hj₀_mem : j₀ ∈ earlySources n .ordArm := by
      have hl := Uτ.window.last .ordArm
      have hn10 : 10 ≤ n := by omega
      have htcut_ge2 : 2 ≤ tCut n := by unfold tCut; omega
      have hcut_ge2 : 2 ≤ cutDeg n .ordArm := le_trans htcut_ge2 (alignUp_le _ _).1
      have hcut_le_end : cutDeg n .ordArm ≤ endDeg n .ordArm :=
        le_trans (Uτ.window.cut.2.2.2 .ordArm)
          (le_trans (Uτ.window.heads .ordArm).2.1 (Uτ.window.heads .ordArm).2.2.1)
      unfold earlySources armSources
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
    have harm_nn : ∀ α : ArmT, ∀ j ∈ (earlySources n α).attach,
        0 ≤ alongSum (fun E i => Uτ.gInc α E i j.1 (Uτ.arm_add2_le α (Finset.mem_filter.mp j.2).1))
          ∅ (Uτ.π.inducedList Uτ.D) := by
      intro α j _
      have hj_arm := (Finset.mem_filter.mp j.2).1
      have hj_spec := Finset.mem_filter.mp hj_arm
      have hj_lt : j.1 < endDeg n α := Finset.mem_range.mp hj_spec.1
      have hval2 : (Uτ.families α).valid (j.1 + 2) := by
        cases α with
        | ordArm => change j.1 + 2 ≤ n; exact Uτ.arm_add2_le .ordArm hj_arm
        | tagArm => change 1 ≤ j.1 + 2 ∧ j.1 + 2 ≤ n; exact ⟨by omega, Uτ.arm_add2_le .tagArm hj_arm⟩
      exact (telescope26 K n ι L plan n3 slot dLift Uτ α j.1 ⟨by omega, hj_spec.2⟩
        ∅ (Uτ.π.inducedList Uτ.D) (Uτ.π.inducedList_nodup Uτ.D) (Finset.disjoint_empty_left _)
        ⟨Uτ.arm_valid α hj_arm, hval2⟩).2
        (fun i hi => ((Uτ.mem_D i).mp ((Uτ.π.mem_inducedList Uτ.D i).mp hi)).2)
    have hord_sum0 :
        (∑ j ∈ (earlySources n .ordArm).attach,
          alongSum (fun E i => Uτ.gInc .ordArm E i j.1 (Uτ.arm_add2_le .ordArm (Finset.mem_filter.mp j.2).1))
            ∅ (Uτ.π.inducedList Uτ.D)) = 0 := by
      unfold D_early at hDe0
      rw [sum_armT] at hDe0
      have h0_nn : 0 ≤ ∑ j ∈ (earlySources n .ordArm).attach,
          alongSum (fun E i => Uτ.gInc .ordArm E i j.1 (Uτ.arm_add2_le .ordArm (Finset.mem_filter.mp j.2).1))
            ∅ (Uτ.π.inducedList Uτ.D) := Finset.sum_nonneg (harm_nn .ordArm)
      have h1_nn : 0 ≤ ∑ j ∈ (earlySources n .tagArm).attach,
          alongSum (fun E i => Uτ.gInc .tagArm E i j.1 (Uτ.arm_add2_le .tagArm (Finset.mem_filter.mp j.2).1))
            ∅ (Uτ.π.inducedList Uτ.D) := Finset.sum_nonneg (harm_nn .tagArm)
      linarith
    let gEarly : ℕ → ℝ := fun j =>
      if hj : j ∈ earlySources n .ordArm then
        alongSum (fun E i => Uτ.gInc .ordArm E i j (Uτ.arm_add2_le .ordArm (Finset.mem_filter.mp hj).1))
          ∅ (Uτ.π.inducedList Uτ.D)
      else 0
    have hgEarly_nn : ∀ j ∈ earlySources n .ordArm, 0 ≤ gEarly j := fun j hj => by
      simp only [gEarly, hj, ↓reduceDIte]
      exact harm_nn .ordArm ⟨j, hj⟩ (Finset.mem_attach _ _)
    have hgEarly_sum0 : ∑ j ∈ earlySources n .ordArm, gEarly j = 0 := by
      rw [← Finset.sum_attach (earlySources n .ordArm) gEarly]
      have hcongr : (∑ j ∈ (earlySources n .ordArm).attach, gEarly j.1) =
          ∑ j ∈ (earlySources n .ordArm).attach,
            alongSum (fun E i => Uτ.gInc .ordArm E i j.1 (Uτ.arm_add2_le .ordArm (Finset.mem_filter.mp j.2).1))
              ∅ (Uτ.π.inducedList Uτ.D) :=
        Finset.sum_congr rfl (fun j _ => by simp only [gEarly, j.2, ↓reduceDIte])
      rw [hcongr]
      exact hord_sum0
    have halong0 :
        alongSum (fun E i => Uτ.gInc .ordArm E i j₀ (by omega)) ∅ (Uτ.π.inducedList U.D) = 0 := by
      have hge0 : 0 ≤ gEarly j₀ := hgEarly_nn j₀ hj₀_mem
      have hle0 : gEarly j₀ ≤ 0 := by
        rw [← hgEarly_sum0]
        exact Finset.single_le_sum hgEarly_nn hj₀_mem
      have heq0 : gEarly j₀ = 0 := le_antisymm hle0 hge0
      simp only [gEarly, hj₀_mem, ↓reduceDIte] at heq0
      rw [hUτ_D] at heq0
      exact heq0
    rw [alongSum_inducedList_D_of_equiv Uτ.π U.D τ hUτ_ord] at halong0
    have hstep_nn : ∀ s : Fin U.D.card,
        0 ≤ Uτ.gInc .ordArm (beforeOfEquiv τ s) (τ s).1 j₀ (by omega) := by
      intro s
      have hnot : (τ s).1 ∉ beforeOfEquiv τ s := by
        intro hm
        rcases (mem_beforeOfEquiv_iff τ s (τ s).1).mp hm with ⟨a, halt, hEq⟩
        have haeq : a = s := τ.injective (Subtype.ext hEq)
        exact lt_irrefl _ (haeq ▸ halt)
      have hfull : slot.FullAt (L (τ s).1) := ((U.mem_D (τ s).1).mp (τ s).2).2
      have hds := slot.FullAt_doubleShadow (ordinary K n ι L (by omega)) (beforeOfEquiv τ s)
        (τ s).1 hnot hfull j₀ (by omega) (by change j₀ ≤ n; omega) (by change j₀ + 2 ≤ n; omega)
      have hC0_pos : (0 : ℝ) < (Cbin n j₀ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j₀ ≤ n)
      have hC2_pos : (0 : ℝ) < (Cbin n (j₀ + 2) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j₀ + 2 ≤ n)
      have hdsR : (Cbin n (j₀ + 2) : ℝ) *
          (vInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ s) (τ s).1 j₀ (by omega) : ℝ) ≤
          (Cbin n j₀ : ℝ) *
          (bInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ s) (τ s).1 (j₀ + 2) (by omega) : ℝ) := by
        exact_mod_cast hds
      unfold TRun.gInc TRun.families armFamily
      have hdiv : (vInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ s) (τ s).1 j₀ (by omega) : ℝ) /
          (Cbin n j₀ : ℝ) ≤
          (bInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ s) (τ s).1 (j₀ + 2) (by omega) : ℝ) /
          (Cbin n (j₀ + 2) : ℝ) := by
        rw [div_le_div_iff₀ hC0_pos hC2_pos]
        linarith
      linarith
    have ht_zero : Uτ.gInc .ordArm (beforeOfEquiv τ t) (τ t).1 j₀ (by omega) = 0 := by
      have hge0 := hstep_nn t
      have hle0 : Uτ.gInc .ordArm (beforeOfEquiv τ t) (τ t).1 j₀ (by omega) ≤ 0 := by
        rw [← halong0]
        exact Finset.single_le_sum (fun s _ => hstep_nn s) (Finset.mem_univ t)
      exact le_antisymm hle0 hge0
    unfold TRun.gInc TRun.families armFamily at ht_zero
    have hC0_pos : (0 : ℝ) < (Cbin n j₀ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j₀ ≤ n)
    have hC2_pos : (0 : ℝ) < (Cbin n (j₀ + 2) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j₀ + 2 ≤ n)
    have hdiv_eq :
        (bInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ t) (τ t).1 (j₀ + 2) (by omega) : ℝ) /
          (Cbin n (j₀ + 2) : ℝ) =
        (vInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ t) (τ t).1 j₀ (by omega) : ℝ) /
          (Cbin n j₀ : ℝ) := by linarith
    rw [div_eq_div_iff (ne_of_gt hC2_pos) (ne_of_gt hC0_pos)] at hdiv_eq
    have hmul_R :
        (Cbin n j₀ : ℝ) *
          (bInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ t) (τ t).1 (j₀ + 2) (by omega) : ℝ) =
        (Cbin n (j₀ + 2) : ℝ) *
          (vInc (ordinary K n ι L (by omega)) (beforeOfEquiv τ t) (τ t).1 j₀ (by omega) : ℝ) := by
      linarith
    exact_mod_cast hmul_R

  have union : U.D ∪ U.H = Finset.univ := by
    rw [← hD1_eq]
    exact hA1_eq
  exact ⟨hX_e,hS0_e,hV_e,hDe_0,hDs_0,hE_0,U.mem_D_iff_FullAt,U.disj_DH,
    union,hR0,hfirst,hk_start⟩

end Paper1
