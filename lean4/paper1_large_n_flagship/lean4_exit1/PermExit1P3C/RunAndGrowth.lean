module

public import PermExit1P3C.UpstreamHooks

@[expose] public section

namespace PermExit1P3C

open scoped BigOperators
open Module

universe u v

/-! ### Helper lemmas for `ArmT` sums and parity-aligned band telescoping -/

theorem sum_armT {α : Type*} [AddCommMonoid α] (f : ArmT → α) :
    ∑ a : ArmT, f a = f .ordArm + f .tagArm := by
  change ∑ a ∈ ({ArmT.ordArm, ArmT.tagArm} : Finset ArmT), f a = _
  rw [Finset.sum_pair]
  decide

theorem bandSources_eq_image (n : ℕ) (W : TWindowBounds n) (α : ArmT) :
    bandSources n α =
      (Finset.range ((endDeg n α - headDeg n α) / 2)).image (fun t => headDeg n α + 2 * t) := by
  have hmod_s : headDeg n α % 2 = endDeg n α % 2 := alignUp_mod2 _ _
  have hs_le : headDeg n α ≤ endDeg n α :=
    le_trans (W.heads α).2.1 (W.heads α).2.2.1
  ext j
  simp only [bandSources, armSources, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨⟨hj_lt, hj_mod⟩, hj_ge⟩
    refine ⟨(j - headDeg n α) / 2, ?_, ?_⟩ <;> omega
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

theorem bandSources_card (n : ℕ) (W : TWindowBounds n) (α : ArmT) :
    (bandSources n α).card = (endDeg n α - headDeg n α) / 2 := by
  rw [bandSources_eq_image n W α, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    dsimp only at hab
    omega

theorem bandSources_card_sum_le_uRad (n : ℕ) (W : TWindowBounds n) :
    (bandSources n .ordArm).card + (bandSources n .tagArm).card ≤ uRad n := by
  rw [bandSources_card n W .ordArm, bandSources_card n W .tagArm]
  have h0 := alignUp_le (midR n - uRad n) (endDeg n .ordArm)
  have h1 := alignUp_le (midR n - uRad n) (endDeg n .tagArm)
  have hmod0 : headDeg n .ordArm % 2 = endDeg n .ordArm % 2 := alignUp_mod2 _ _
  have hmod1 : headDeg n .tagArm % 2 = endDeg n .tagArm % 2 := alignUp_mod2 _ _
  have hadd : endDeg n .ordArm + endDeg n .tagArm = n := W.ends.2.2.1
  have hu : uRad n ≤ midR n := W.radii.2.2
  have hs0_le : headDeg n .ordArm ≤ endDeg n .ordArm :=
    le_trans (W.heads .ordArm).2.1 (W.heads .ordArm).2.2.1
  have hs1_le : headDeg n .tagArm ≤ endDeg n .tagArm :=
    le_trans (W.heads .tagArm).2.1 (W.heads .tagArm).2.2.1
  unfold headDeg at hmod0 hmod1 hs0_le hs1_le ⊢
  unfold midR at *
  omega

theorem sum_bandSources_telescope (n : ℕ) (W : TWindowBounds n) (α : ArmT) (f : ℕ → ℝ) :
    ∑ j ∈ bandSources n α, (f (j + 2) - f j) = f (endDeg n α) - f (headDeg n α) := by
  have hmod_s : headDeg n α % 2 = endDeg n α % 2 := alignUp_mod2 _ _
  have hs_le : headDeg n α ≤ endDeg n α :=
    le_trans (W.heads α).2.1 (W.heads α).2.2.1
  set k := (endDeg n α - headDeg n α) / 2
  rw [bandSources_eq_image n W α, Finset.sum_image]
  · have hEq : ∀ t : ℕ, f (headDeg n α + 2 * t + 2) - f (headDeg n α + 2 * t) =
        f (headDeg n α + 2 * (t + 1)) - f (headDeg n α + 2 * t) := fun t => by ring_nf
    simp_rw [hEq]
    rw [Finset.sum_range_sub (fun t => f (headDeg n α + 2 * t)) k]
    have htop : headDeg n α + 2 * k = endDeg n α := by unfold k; omega
    rw [htop]
    simp
  · intro a _ b _ hab
    dsimp only at hab
    omega

theorem mem_bandSources_lastSrc (n : ℕ) (W : TWindowBounds n) (α : ArmT) :
    lastSrc n α ∈ bandSources n α := by
  have hl := W.last α
  unfold bandSources armSources
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

theorem mem_bandSources_prevSrc (n : ℕ) (W : TWindowBounds n) (α : ArmT) :
    lastSrc n α - 2 ∈ bandSources n α := by
  have hl := W.last α
  unfold bandSources armSources
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

/-! ### Block index and Contract 15/25: `TRun` -/

/-- Priority block rank `0..4` for the five-class partition `[X, D, H, S₀, V]`. -/
def blockIdx {ι : Type v} [DecidableEq ι] (X D H S0 : Finset ι) (i : ι) : ℕ :=
  if i ∈ X then 0
  else if i ∈ D then 1
  else if i ∈ H then 2
  else if i ∈ S0 then 3
  else 4

/-- Contract 15/25: `TRun`. Unweighted run carrying the priority partition `[X, D, H, S₀, V]`,
a compatible total order `π`, and all verified unweighted numerical hypotheses (strictly `Type v`,
zero default-valued type fields, strict unweighted isolation). -/
structure TRun (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n)
    (plan : UpstreamNumericPlan) (n3 : 3 ≤ n)
    (slot : SlotHooks K n ι L (by omega)) (dLift : GridLift K n ι L) : Type v where
  num : NumericT plan n
  nz : ∀ i : ι, ∀ t : Fin n, L i t ≠ 0
  π : IndexOrder ι
  X : Finset ι
  D : Finset ι
  H : Finset ι
  S0 : Finset ι
  V : Finset ι
  disj_XD : Disjoint X D
  disj_XH : Disjoint X H
  disj_XS : Disjoint X S0
  disj_XV : Disjoint X V
  disj_DH : Disjoint D H
  disj_DS : Disjoint D S0
  disj_DV : Disjoint D V
  disj_HS : Disjoint H S0
  disj_HV : Disjoint H V
  disj_SV : Disjoint S0 V
  cover_univ : X ∪ D ∪ H ∪ S0 ∪ V = Finset.univ
  mem_V : ∀ i, i ∈ V ↔ slot.width i ≤ midR n
  mem_X : ∀ i, i ∈ X ↔ midR n < slot.width i ∧ slot.width i ≤ 562 * n / 1000
  mem_D : ∀ i, i ∈ D ↔ 562 * n / 1000 < slot.width i ∧ slot.FullAt (L i)
  mem_S0 : ∀ i, i ∈ S0 ↔
    562 * n / 1000 < slot.width i ∧ ¬ slot.FullAt (L i) ∧ SmallClosedBand n slot i
  mem_H : ∀ i, i ∈ H ↔
    562 * n / 1000 < slot.width i ∧ ¬ slot.FullAt (L i) ∧ ¬ SmallClosedBand n slot i
  order_block : ∀ a b : ι,
    blockIdx X D H S0 a < blockIdx X D H S0 b → π.enum.symm a < π.enum.symm b

namespace TRun

variable {K : Type u} [Field K] [CharZero K] {n : ℕ}
  {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
  {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
  {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}

/-- `2 ≤ n` derived from `n3`. -/
theorem n2 (_U : TRun K n ι L plan n3 slot dLift) : 2 ≤ n := by omega

/-- The two unweighted evaluation families (`ordinary` on `.ordArm`, `marked` on `.tagArm`). -/
noncomputable def families (_U : TRun K n ι L plan n3 slot dLift) :
    ArmT → EvalFamily K n ι L (by omega) :=
  armFamily K n ι L n3 dLift

/-- Chosen `CrossEntropy n` witness from `U.num`. -/
noncomputable def ce (U : TRun K n ι L plan n3 slot dLift) : CrossEntropy n :=
  Classical.choose U.num.2.2

/-- Underlying `TBoardScale n`. -/
noncomputable def boards (U : TRun K n ι L plan n3 slot dLift) : TBoardScale n :=
  U.ce.boards

/-- Underlying `TWindowBounds n`. -/
noncomputable def window (U : TRun K n ι L plan n3 slot dLift) : TWindowBounds n :=
  U.boards.window

/-- Underlying `LocalNumericData`. -/
noncomputable def loc (U : TRun K n ι L plan n3 slot dLift) :
    LocalNumericData plan.c0 plan.C_big plan.remainder plan.N0 n :=
  Classical.choice U.num.2.1

theorem hp (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    lastSrc n α + 2 = endDeg n α := (U.window.last α).1

theorem he (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    1 ≤ endDeg n α ∧ endDeg n α < n := by
  have hl := U.window.last α
  omega

theorem end_le (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    endDeg n α ≤ n := le_of_lt (U.he α).2

theorem last_le (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    lastSrc n α ≤ n := by have := U.hp α; have := U.he α; omega

theorem arm_lt (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) {j : ℕ}
    (hj : j ∈ armSources n α) : j < n := by
  have h1 : j < endDeg n α := (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  have h2 := U.he α
  omega

theorem arm_le (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) {j : ℕ}
    (hj : j ∈ armSources n α) : j ≤ n := le_of_lt (U.arm_lt α hj)

theorem arm_add2_le (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) {j : ℕ}
    (hj : j ∈ armSources n α) : j + 2 ≤ n := by
  have h1 := Finset.mem_filter.mp hj
  have hlt : j < endDeg n α := Finset.mem_range.mp h1.1
  have hmod : j % 2 = endDeg n α % 2 := h1.2
  have h2 := U.he α
  omega

theorem arm_valid (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) {j : ℕ}
    (hj : j ∈ armSources n α) : (U.families α).valid j := by
  have h1 := Finset.mem_filter.mp hj
  have hlt : j < endDeg n α := Finset.mem_range.mp h1.1
  have hmod : j % 2 = endDeg n α % 2 := h1.2
  have h2 := U.he α
  cases α with
  | ordArm =>
    change j ≤ n
    omega
  | tagArm =>
    have hodd : Odd (endDeg n .tagArm) := U.window.ends.2.1
    obtain ⟨k, hk⟩ := hodd
    change 1 ≤ j ∧ j ≤ n
    omega

theorem arm_surjective (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) {j : ℕ}
    (hj : j ∈ armSources n α) : Function.Surjective ((U.families α).π j) := by
  cases α with
  | ordArm => exact ordinary_pi_surjective j
  | tagArm => exact marked_pi_surjective (n3 := n3) dLift (U.arm_valid .tagArm hj)

theorem end_valid (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    (U.families α).valid (endDeg n α) := by
  have h := U.he α
  cases α with
  | ordArm => change endDeg n .ordArm ≤ n; omega
  | tagArm => change 1 ≤ endDeg n .tagArm ∧ endDeg n .tagArm ≤ n; omega

theorem end_surjective (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    Function.Surjective ((U.families α).π (endDeg n α)) := by
  have h := U.he α
  cases α with
  | ordArm => exact ordinary_pi_surjective _
  | tagArm => exact marked_pi_surjective (n3 := n3) dLift ⟨h.1, le_of_lt h.2⟩

theorem last_valid (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    (U.families α).valid (lastSrc n α) := by
  have hl := U.window.last α
  cases α with
  | ordArm => change lastSrc n .ordArm ≤ n; omega
  | tagArm => change 1 ≤ lastSrc n .tagArm ∧ lastSrc n .tagArm ≤ n; omega

theorem last_surjective (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    Function.Surjective ((U.families α).π (lastSrc n α)) := by
  have hl := U.window.last α
  cases α with
  | ordArm => exact ordinary_pi_surjective _
  | tagArm => exact marked_pi_surjective (n3 := n3) dLift ⟨by omega, by omega⟩

theorem end_recover_zero (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    RRank (U.families α) Finset.univ (endDeg n α) (U.end_le α) = 0 := by
  have h := U.he α
  cases α with
  | ordArm =>
    exact (recoverOrd21 K n ι L n3 dLift (endDeg n .ordArm) h.2 (0 : Op K n (endDeg n .ordArm))).2
  | tagArm =>
    exact (recoverTag21 K n ι L n3 dLift (endDeg n .tagArm) ⟨h.1, le_of_lt h.2⟩
      (0 : evalSpace K n true (endDeg n .tagArm))).2.2

theorem arm_recover_zero (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) {j : ℕ}
    (hj : j ∈ armSources n α) :
    RRank (U.families α) Finset.univ j (U.arm_le α hj) = 0 := by
  have hlt := U.arm_lt α hj
  cases α with
  | ordArm =>
    exact (recoverOrd21 K n ι L n3 dLift j hlt (0 : Op K n j)).2
  | tagArm =>
    have hv := U.arm_valid .tagArm hj
    exact (recoverTag21 K n ι L n3 dLift j hv (0 : evalSpace K n true j)).2.2

/-- Prefix batch `D₁ = X ∪ D`. -/
def D1 (U : TRun K n ι L plan n3 slot dLift) : Finset ι := U.X ∪ U.D

/-- Main prefix `A₁ = D₁ ∪ H`. -/
def A1 (U : TRun K n ι L plan n3 slot dLift) : Finset ι := U.D1 ∪ U.H

/-- Pre-tail set `C = A₁ ∪ S₀`. -/
def Cset (U : TRun K n ι L plan n3 slot dLift) : Finset ι := U.A1 ∪ U.S0

theorem mem_D_iff_FullAt (U : TRun K n ι L plan n3 slot dLift) (i : ι) :
    i ∈ U.D ↔ slot.FullAt (L i) := by
  rw [U.mem_D]
  constructor
  · exact And.right
  · intro hf
    refine ⟨?_, hf⟩
    have hw := slot.FullAt_width i hf
    change 562 * n / 1000 < slot.width i
    unfold SlotHooks.width
    omega

theorem blockIdx_of_mem_X (U : TRun K n ι L plan n3 slot dLift) {i : ι} (hi : i ∈ U.X) :
    blockIdx U.X U.D U.H U.S0 i = 0 := by
  simp [blockIdx, hi]

theorem blockIdx_of_mem_D (U : TRun K n ι L plan n3 slot dLift) {i : ι} (hi : i ∈ U.D) :
    blockIdx U.X U.D U.H U.S0 i = 1 := by
  have hX : i ∉ U.X := Finset.disjoint_right.mp U.disj_XD hi
  simp [blockIdx, hX, hi]

theorem blockIdx_of_mem_H (U : TRun K n ι L plan n3 slot dLift) {i : ι} (hi : i ∈ U.H) :
    blockIdx U.X U.D U.H U.S0 i = 2 := by
  have hX : i ∉ U.X := Finset.disjoint_right.mp U.disj_XH hi
  have hD : i ∉ U.D := Finset.disjoint_right.mp U.disj_DH hi
  simp [blockIdx, hX, hD, hi]

theorem blockIdx_of_mem_S0 (U : TRun K n ι L plan n3 slot dLift) {i : ι} (hi : i ∈ U.S0) :
    blockIdx U.X U.D U.H U.S0 i = 3 := by
  have hX : i ∉ U.X := Finset.disjoint_right.mp U.disj_XS hi
  have hD : i ∉ U.D := Finset.disjoint_right.mp U.disj_DS hi
  have hH : i ∉ U.H := Finset.disjoint_right.mp U.disj_HS hi
  simp [blockIdx, hX, hD, hH, hi]

theorem blockIdx_of_mem_V (U : TRun K n ι L plan n3 slot dLift) {i : ι} (hi : i ∈ U.V) :
    blockIdx U.X U.D U.H U.S0 i = 4 := by
  have hX : i ∉ U.X := Finset.disjoint_right.mp U.disj_XV hi
  have hD : i ∉ U.D := Finset.disjoint_right.mp U.disj_DV hi
  have hH : i ∉ U.H := Finset.disjoint_right.mp U.disj_HV hi
  have hS : i ∉ U.S0 := Finset.disjoint_right.mp U.disj_SV hi
  simp [blockIdx, hX, hD, hH, hS]

theorem mem_five_cases (U : TRun K n ι L plan n3 slot dLift) (i : ι) :
    i ∈ U.X ∨ i ∈ U.D ∨ i ∈ U.H ∨ i ∈ U.S0 ∨ i ∈ U.V := by
  have h : i ∈ U.X ∪ U.D ∪ U.H ∪ U.S0 ∪ U.V := by rw [U.cover_univ]; exact Finset.mem_univ i
  simp only [Finset.mem_union] at h
  tauto

theorem Cset_union_V (U : TRun K n ι L plan n3 slot dLift) :
    U.Cset ∪ U.V = Finset.univ := U.cover_univ

theorem disj_Cset_V (U : TRun K n ι L plan n3 slot dLift) :
    Disjoint U.Cset U.V := by
  unfold Cset A1 D1
  rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
  exact ⟨⟨⟨U.disj_XV, U.disj_DV⟩, U.disj_HV⟩, U.disj_SV⟩

theorem sdiff_Cset_eq_V (U : TRun K n ι L plan n3 slot dLift) :
    Finset.univ \ U.Cset = U.V := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro hnot
    have hmem : i ∈ U.Cset ∪ U.V := by rw [U.Cset_union_V]; exact Finset.mem_univ i
    rcases Finset.mem_union.mp hmem with hC | hV
    · exact absurd hC hnot
    · exact hV
  · intro hV
    exact Finset.disjoint_right.mp U.disj_Cset_V hV

/-- Single endpoint height sum `H(E) = ∑_{i ∈ E} H_{i, ℓ₀}`. -/
noncomputable def Hsum (_U : TRun K n ι L plan n3 slot dLift) (E : Finset ι) : ℕ :=
  ∑ i ∈ E, slot.Htrue i (endDeg n .ordArm)

theorem Hsum_le_mul (U : TRun K n ι L plan n3 slot dLift) (E : Finset ι) :
    U.Hsum E ≤ endDim n * E.card := by
  unfold Hsum endDim
  calc ∑ i ∈ E, slot.Htrue i (endDeg n .ordArm)
      ≤ ∑ _i ∈ E, Cbin n (endDeg n .ordArm) :=
        Finset.sum_le_sum (fun i _ => slot.Htrue_le_Cbin i (endDeg n .ordArm) (U.end_le .ordArm))
    _ = E.card * Cbin n (endDeg n .ordArm) := by rw [Finset.sum_const, smul_eq_mul]
    _ = Cbin n (endDeg n .ordArm) * E.card := mul_comm _ _

/-- Single endpoint height loss `T(E) = d |E| - H(E)`. -/
noncomputable def Tloss (U : TRun K n ι L plan n3 slot dLift) (E : Finset ι) : ℕ :=
  endDim n * E.card - U.Hsum E

/-- Combined endpoint kernel rank `K_end(E) = k^0_{ℓ₀}(E) + k^1_{ℓ₁}(E)`. -/
noncomputable def Kend (U : TRun K n ι L plan n3 slot dLift) (E : Finset ι) : ℕ :=
  ∑ α : ArmT, kRank (U.families α) E (endDeg n α) (U.end_le α)

/-- Unweighted potential `Ξ(E) = ∑_all c_j^α(E) / C_j - (K_end(E) + T(E)) / d`. -/
noncomputable def Xi (U : TRun K n ι L plan n3 slot dLift) (E : Finset ι) : ℝ :=
  (∑ α : ArmT, ∑ j ∈ (armSources n α).attach,
      (cRank (U.families α) E j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ)) -
    ((U.Kend E + U.Tloss E : ℕ) : ℝ) / (endDim n : ℝ)

/-- Single cross-pairing slack `σ = (H(M) + d^2 - z^0_{ℓ₀}(M) - z^1_{ℓ₁}(M)) / d`. -/
noncomputable def sigma (U : TRun K n ι L plan n3 slot dLift) : ℝ :=
  (((U.Hsum Finset.univ + (endDim n) ^ 2 : ℕ) : ℝ) -
    ((zRank (U.families .ordArm) Finset.univ (endDeg n .ordArm) (U.end_le .ordArm) +
      zRank (U.families .tagArm) Finset.univ (endDeg n .tagArm) (U.end_le .tagArm) : ℕ) : ℝ)) /
    (endDim n : ℝ)

/-- Post-`A₁` endpoint kernel increment `q_α = k^α_{ℓ_α}(M) - k^α_{ℓ_α}(A₁)`. -/
noncomputable def qArm (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) : ℕ :=
  kRank (U.families α) Finset.univ (endDeg n α) (U.end_le α) -
    kRank (U.families α) U.A1 (endDeg n α) (U.end_le α)

/-- Tail endpoint kernel increment `κ_α = k^α_{ℓ_α}(M) - k^α_{ℓ_α}(C)`. -/
noncomputable def kappaArm (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) : ℕ :=
  kRank (U.families α) Finset.univ (endDeg n α) (U.end_le α) -
    kRank (U.families α) U.Cset (endDeg n α) (U.end_le α)

/-- Normalized single-arrow increment `g^α_{i, j}(E) = b^α_{i, j+2}(E) / C_{j+2} - v^α_{i, j}(E) / C_j`. -/
noncomputable def gInc (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) (E : Finset ι)
    (i : ι) (j : ℕ) (hj2 : j + 2 ≤ n) : ℝ :=
  (bInc (U.families α) E i (j + 2) hj2 : ℝ) / (Cbin n (j + 2) : ℝ) -
    (vInc (U.families α) E i j (by omega) : ℝ) / (Cbin n j : ℝ)

/-- Per-parent trace loss `P_i^tr = 1 - H_{i, ℓ₀} / d + ∑_{band} g^α_{i, j}`. -/
noncomputable def P_tr (U : TRun K n ι L plan n3 slot dLift) (i : ι) : ℝ :=
  1 - (slot.Htrue i (endDeg n .ordArm) : ℝ) / (endDim n : ℝ) +
    ∑ α : ArmT, ∑ j ∈ (bandSources n α).attach,
      U.gInc α (U.π.beforeEl i) i j.1
        (U.arm_add2_le α (Finset.mem_filter.mp j.2).1)

/-- Total trace energy `E_tr = ∑_{i ∈ H} P_i^tr`. -/
noncomputable def E_tr (U : TRun K n ι L plan n3 slot dLift) : ℝ :=
  ∑ i ∈ U.H, U.P_tr i

/-- High positions on arm `α`: `i ∈ H` with `2 * v^α_{i, p_α} > C_{p_α}`. -/
noncomputable def highSet (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) : Finset ι :=
  U.H.filter (fun i =>
    Cbin n (lastSrc n α) < 2 * vInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α))

/-- Low positions on arm `α`: `i ∈ H` with `2 * v^α_{i, p_α} ≤ C_{p_α}`. -/
noncomputable def lowSet (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) : Finset ι :=
  U.H.filter (fun i =>
    ¬ (Cbin n (lastSrc n α) <
      2 * vInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α)))

/-- Unconstrained extremality loss `θ_α = ∑_{i ∈ H} min(v_{i, p}, C_p - v_{i, p})`. -/
noncomputable def thetaArm (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) : ℕ :=
  ∑ i ∈ U.H,
    min (vInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α))
        (Cbin n (lastSrc n α) - vInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α))

/-- Target-kernel extremality loss `ψ_α = ∑_{i ∈ H} min(b_{i, p}, C_p - b_{i, p})`. -/
noncomputable def psiArm (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) : ℕ :=
  ∑ i ∈ U.H,
    min (bInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α))
        (Cbin n (lastSrc n α) - bInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α))

/-- Per-parent arm extremality loss `Λ_{α, i}`. -/
noncomputable def LambdaAt (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) (i : ι) : ℝ :=
  ((min (vInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α))
        (Cbin n (lastSrc n α) - vInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α)) +
    min (bInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α))
        (Cbin n (lastSrc n α) - bInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α)) : ℕ) : ℝ) /
      (Cbin n (lastSrc n α) : ℝ) +
    if i ∈ U.lowSet α then
      (bInc (U.families α) (U.π.beforeEl i) i (endDeg n α) (U.end_le α) : ℝ) / (endDim n : ℝ)
    else 0

/-- Total arm extremality loss `Λ_α = (θ_α + ψ_α) / C_{p_α} + (∑_{i ∈ low} b_{i, ℓ_α}) / d`. -/
noncomputable def LambdaArm (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) : ℝ :=
  ((U.thetaArm α + U.psiArm α : ℕ) : ℝ) / (Cbin n (lastSrc n α) : ℝ) +
    ((∑ i ∈ U.lowSet α,
      bInc (U.families α) (U.π.beforeEl i) i (endDeg n α) (U.end_le α) : ℕ) : ℝ) /
      (endDim n : ℝ)

theorem sum_LambdaAt_eq_LambdaArm (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    ∑ i ∈ U.H, U.LambdaAt α i = U.LambdaArm α := by
  unfold LambdaAt LambdaArm thetaArm psiArm
  rw [Finset.sum_add_distrib]
  congr 1
  · simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    congr 1
    push_cast
    rw [Finset.sum_add_distrib]
  · rw [← Finset.sum_filter]
    have hfilt : U.H.filter (fun i => i ∈ U.lowSet α) = U.lowSet α := by
      ext i
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hi => (Finset.mem_filter.mp hi).1
    rw [hfilt]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    congr 1
    push_cast
    rfl

end TRun

/-! ### Constructors of `TRun` (default order and prescribed `D`-enumeration) -/

/-- Build an `IndexOrder ι` from a five-way disjoint partition `[X, D, H, S₀, V]` with a prescribed
enumeration `τ : Fin D.card ≃ ↥D` on block `D`. -/
noncomputable def mkBlockOrder {ι : Type v} [Fintype ι] [DecidableEq ι]
    (X D H S0 V : Finset ι)
    (hXD : Disjoint X D) (hXH : Disjoint X H) (hXS : Disjoint X S0) (hXV : Disjoint X V)
    (hDH : Disjoint D H) (hDS : Disjoint D S0) (hDV : Disjoint D V)
    (hHS : Disjoint H S0) (hHV : Disjoint H V) (hSV : Disjoint S0 V)
    (hcov : X ∪ D ∪ H ∪ S0 ∪ V = Finset.univ)
    (τ : Fin D.card ≃ ↥D) :
    { π : IndexOrder ι //
      (∀ a b : ι, blockIdx X D H S0 a < blockIdx X D H S0 b → π.enum.symm a < π.enum.symm b) ∧
      (∀ s t : Fin D.card, s < t → π.enum.symm (τ s).1 < π.enum.symm (τ t).1) } := by
  classical
  let eX : Fin X.card ≃ ↥X := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
  let eH : Fin H.card ≃ ↥H := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
  let eS : Fin S0.card ≃ ↥S0 := (Fintype.equivFinOfCardEq (Fintype.card_coe S0)).symm
  let eV : Fin V.card ≃ ↥V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let listX : List ι := (List.finRange X.card).map (fun s => (eX s).1)
  let listD : List ι := (List.finRange D.card).map (fun s => (τ s).1)
  let listH : List ι := (List.finRange H.card).map (fun s => (eH s).1)
  let listS : List ι := (List.finRange S0.card).map (fun s => (eS s).1)
  let listV : List ι := (List.finRange V.card).map (fun s => (eV s).1)
  let Lall : List ι := listX ++ listD ++ listH ++ listS ++ listV
  have hmemX : ∀ x, x ∈ listX ↔ x ∈ X := fun x => by
    simp only [listX, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨s, hs⟩ => hs ▸ (eX s).2, fun hx => ⟨eX.symm ⟨x, hx⟩, by simp⟩⟩
  have hmemD : ∀ x, x ∈ listD ↔ x ∈ D := fun x => by
    simp only [listD, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨s, hs⟩ => hs ▸ (τ s).2, fun hx => ⟨τ.symm ⟨x, hx⟩, by simp⟩⟩
  have hmemH : ∀ x, x ∈ listH ↔ x ∈ H := fun x => by
    simp only [listH, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨s, hs⟩ => hs ▸ (eH s).2, fun hx => ⟨eH.symm ⟨x, hx⟩, by simp⟩⟩
  have hmemS : ∀ x, x ∈ listS ↔ x ∈ S0 := fun x => by
    simp only [listS, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨s, hs⟩ => hs ▸ (eS s).2, fun hx => ⟨eS.symm ⟨x, hx⟩, by simp⟩⟩
  have hmemV : ∀ x, x ∈ listV ↔ x ∈ V := fun x => by
    simp only [listV, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨s, hs⟩ => hs ▸ (eV s).2, fun hx => ⟨eV.symm ⟨x, hx⟩, by simp⟩⟩
  have hndX : listX.Nodup := (List.nodup_finRange _).map (fun a b h => eX.injective (Subtype.ext h))
  have hndD : listD.Nodup := (List.nodup_finRange _).map (fun a b h => τ.injective (Subtype.ext h))
  have hndH : listH.Nodup := (List.nodup_finRange _).map (fun a b h => eH.injective (Subtype.ext h))
  have hndS : listS.Nodup := (List.nodup_finRange _).map (fun a b h => eS.injective (Subtype.ext h))
  have hndV : listV.Nodup := (List.nodup_finRange _).map (fun a b h => eV.injective (Subtype.ext h))
  have hnd_all : Lall.Nodup := by
    unfold Lall
    rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨⟨hndX, hndD, ?_⟩, hndH, ?_⟩, hndS, ?_⟩, hndV, ?_⟩
    · intro a ha b hb hEq; subst hEq
      exact Finset.disjoint_left.mp hXD ((hmemX a).mp ha) ((hmemD a).mp hb)
    · intro a ha b hb hEq; subst hEq
      rcases List.mem_append.mp ha with h1 | h1
      · exact Finset.disjoint_left.mp hXH ((hmemX a).mp h1) ((hmemH a).mp hb)
      · exact Finset.disjoint_left.mp hDH ((hmemD a).mp h1) ((hmemH a).mp hb)
    · intro a ha b hb hEq; subst hEq
      rcases List.mem_append.mp ha with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact Finset.disjoint_left.mp hXS ((hmemX a).mp h2) ((hmemS a).mp hb)
        · exact Finset.disjoint_left.mp hDS ((hmemD a).mp h2) ((hmemS a).mp hb)
      · exact Finset.disjoint_left.mp hHS ((hmemH a).mp h1) ((hmemS a).mp hb)
    · intro a ha b hb hEq; subst hEq
      rcases List.mem_append.mp ha with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · rcases List.mem_append.mp h2 with h3 | h3
          · exact Finset.disjoint_left.mp hXV ((hmemX a).mp h3) ((hmemV a).mp hb)
          · exact Finset.disjoint_left.mp hDV ((hmemD a).mp h3) ((hmemV a).mp hb)
        · exact Finset.disjoint_left.mp hHV ((hmemH a).mp h2) ((hmemV a).mp hb)
      · exact Finset.disjoint_left.mp hSV ((hmemS a).mp h1) ((hmemV a).mp hb)
  have hmem_all : ∀ x : ι, x ∈ Lall := by
    intro x
    have hx : x ∈ X ∪ D ∪ H ∪ S0 ∪ V := by rw [hcov]; exact Finset.mem_univ x
    simp only [Finset.mem_union] at hx
    unfold Lall
    simp only [List.mem_append, hmemX, hmemD, hmemH, hmemS, hmemV]
    tauto
  let enumEquiv : Fin Lall.length ≃ ι :=
    Equiv.ofBijective (fun k => Lall.get k)
      ⟨fun a b h => by
         have := (List.nodup_iff_injective_get.mp hnd_all) h
         exact this,
       fun x => by
         obtain ⟨k, hk⟩ := List.mem_iff_get.mp (hmem_all x)
         exact ⟨k, hk⟩⟩
  let π : IndexOrder ι := ⟨Lall.length, enumEquiv⟩
  have hlenX : listX.length = X.card := by simp [listX]
  have hlenD : listD.length = D.card := by simp [listD]
  have hlenH : listH.length = H.card := by simp [listH]
  have hlenS : listS.length = S0.card := by simp [listS]
  have hlenV : listV.length = V.card := by simp [listV]
  have hlenAll : Lall.length = X.card + D.card + H.card + S0.card + V.card := by
    simp only [Lall, List.length_append, hlenX, hlenD, hlenH, hlenS, hlenV]
  have hidx_X : ∀ a ∈ X, (π.enum.symm a).val < X.card := by
    intro a ha
    let k := eX.symm ⟨a, ha⟩
    have hlt : k.val < Lall.length := by rw [hlenAll]; omega
    have hget : Lall.get ⟨k.val, hlt⟩ = a := by
      simp only [Lall, List.get_eq_getElem]
      rw [List.getElem_append_left (by simp only [List.length_append, hlenX, hlenD, hlenH, hlenS]; omega),
        List.getElem_append_left (by simp only [List.length_append, hlenX, hlenD, hlenH]; omega),
        List.getElem_append_left (by simp only [List.length_append, hlenX, hlenD]; omega),
        List.getElem_append_left (by rw [hlenX]; exact k.2)]
      simp [listX, k]
    have hsymm : π.enum.symm a = ⟨k.val, hlt⟩ := by
      apply π.enum.injective
      rw [Equiv.apply_symm_apply]
      exact hget.symm
    rw [hsymm]
    exact k.2
  have hidx_D : ∀ s : Fin D.card, (π.enum.symm (τ s).1).val = X.card + s.val := by
    intro s
    have hlt : X.card + s.val < Lall.length := by rw [hlenAll]; omega
    have hget : Lall.get ⟨X.card + s.val, hlt⟩ = (τ s).1 := by
      simp only [Lall, List.get_eq_getElem]
      rw [List.getElem_append_left (by simp only [List.length_append, hlenX, hlenD, hlenH, hlenS]; omega),
        List.getElem_append_left (by simp only [List.length_append, hlenX, hlenD, hlenH]; omega),
        List.getElem_append_left (by simp only [List.length_append, hlenX, hlenD]; omega),
        List.getElem_append_right (by rw [hlenX]; omega)]
      have hsub : X.card + s.val - listX.length = s.val := by rw [hlenX]; omega
      simp [listD, hsub]
    have hsymm : π.enum.symm (τ s).1 = ⟨X.card + s.val, hlt⟩ := by
      apply π.enum.injective
      rw [Equiv.apply_symm_apply]
      exact hget.symm
    rw [hsymm]
  have hidx_D_bounds : ∀ a ∈ D, X.card ≤ (π.enum.symm a).val ∧ (π.enum.symm a).val < X.card + D.card := by
    intro a ha
    let s := τ.symm ⟨a, ha⟩
    have heq : (τ s).1 = a := by simp [s]
    have h := hidx_D s
    rw [heq] at h
    omega
  have hidx_H : ∀ a ∈ H,
      X.card + D.card ≤ (π.enum.symm a).val ∧ (π.enum.symm a).val < X.card + D.card + H.card := by
    intro a ha
    let k := eH.symm ⟨a, ha⟩
    have hlt : X.card + D.card + k.val < Lall.length := by rw [hlenAll]; omega
    have hget : Lall.get ⟨X.card + D.card + k.val, hlt⟩ = a := by
      simp only [Lall, List.get_eq_getElem]
      rw [List.getElem_append_left (by simp only [List.length_append, hlenX, hlenD, hlenH, hlenS]; omega),
        List.getElem_append_left (by simp only [List.length_append, hlenX, hlenD, hlenH]; omega),
        List.getElem_append_right (by simp only [List.length_append, hlenX, hlenD]; omega)]
      have hsub : X.card + D.card + k.val - (listX.length + listD.length) = k.val := by
        rw [hlenX, hlenD]; omega
      simp only [listH, List.getElem_map, List.getElem_finRange, List.length_append, hsub]
      simp [k]
    have hsymm : π.enum.symm a = ⟨X.card + D.card + k.val, hlt⟩ := by
      apply π.enum.injective
      rw [Equiv.apply_symm_apply]
      exact hget.symm
    rw [hsymm]
    dsimp only
    omega
  have hidx_S : ∀ a ∈ S0,
      X.card + D.card + H.card ≤ (π.enum.symm a).val ∧
        (π.enum.symm a).val < X.card + D.card + H.card + S0.card := by
    intro a ha
    let k := eS.symm ⟨a, ha⟩
    have hlt : X.card + D.card + H.card + k.val < Lall.length := by rw [hlenAll]; omega
    have hget : Lall.get ⟨X.card + D.card + H.card + k.val, hlt⟩ = a := by
      simp only [Lall, List.get_eq_getElem]
      rw [List.getElem_append_left (by simp only [List.length_append, hlenX, hlenD, hlenH, hlenS]; omega),
        List.getElem_append_right (by simp only [List.length_append, hlenX, hlenD, hlenH]; omega)]
      have hsub : X.card + D.card + H.card + k.val - (listX.length + listD.length + listH.length) = k.val := by
        rw [hlenX, hlenD, hlenH]; omega
      simp only [listS, List.getElem_map, List.getElem_finRange, List.length_append, hsub]
      simp [k]
    have hsymm : π.enum.symm a = ⟨X.card + D.card + H.card + k.val, hlt⟩ := by
      apply π.enum.injective
      rw [Equiv.apply_symm_apply]
      exact hget.symm
    rw [hsymm]
    dsimp only
    omega
  have hidx_V : ∀ a ∈ V, X.card + D.card + H.card + S0.card ≤ (π.enum.symm a).val := by
    intro a ha
    let k := eV.symm ⟨a, ha⟩
    have hlt : X.card + D.card + H.card + S0.card + k.val < Lall.length := by rw [hlenAll]; omega
    have hget : Lall.get ⟨X.card + D.card + H.card + S0.card + k.val, hlt⟩ = a := by
      simp only [Lall, List.get_eq_getElem]
      rw [List.getElem_append_right (by simp only [List.length_append, hlenX, hlenD, hlenH, hlenS]; omega)]
      have hsub : X.card + D.card + H.card + S0.card + k.val -
          (listX.length + listD.length + listH.length + listS.length) = k.val := by
        rw [hlenX, hlenD, hlenH, hlenS]; omega
      simp only [listV, List.getElem_map, List.getElem_finRange, List.length_append, hsub]
      simp [k]
    have hsymm : π.enum.symm a = ⟨X.card + D.card + H.card + S0.card + k.val, hlt⟩ := by
      apply π.enum.injective
      rw [Equiv.apply_symm_apply]
      exact hget.symm
    rw [hsymm]
    dsimp only
    omega
  refine ⟨π, ?_, ?_⟩
  · intro a b hlt
    change (π.enum.symm a).val < (π.enum.symm b).val
    have hmem_a : a ∈ X ∨ a ∈ D ∨ a ∈ H ∨ a ∈ S0 ∨ a ∈ V := by
      have hx : a ∈ X ∪ D ∪ H ∪ S0 ∪ V := by rw [hcov]; exact Finset.mem_univ a
      simp only [Finset.mem_union] at hx; tauto
    have hmem_b : b ∈ X ∨ b ∈ D ∨ b ∈ H ∨ b ∈ S0 ∨ b ∈ V := by
      have hx : b ∈ X ∪ D ∪ H ∪ S0 ∪ V := by rw [hcov]; exact Finset.mem_univ b
      simp only [Finset.mem_union] at hx; tauto
    rcases hmem_a with ha | ha | ha | ha | ha <;> rcases hmem_b with hb | hb | hb | hb | hb
    all_goals
      simp only [blockIdx, ha, hb, Finset.disjoint_right.mp hXD, Finset.disjoint_right.mp hXH,
            Finset.disjoint_right.mp hXS, Finset.disjoint_right.mp hXV,
            Finset.disjoint_right.mp hDH, Finset.disjoint_right.mp hDS,
            Finset.disjoint_right.mp hDV, Finset.disjoint_right.mp hHS,
            Finset.disjoint_right.mp hHV, Finset.disjoint_right.mp hSV,
            ↓reduceIte] at hlt
      first
      | omega
      | (have := hidx_X a ha; have := hidx_D_bounds b hb; omega)
      | (have := hidx_X a ha; have := hidx_H b hb; omega)
      | (have := hidx_X a ha; have := hidx_S b hb; omega)
      | (have := hidx_X a ha; have := hidx_V b hb; omega)
      | (have := hidx_D_bounds a ha; have := hidx_H b hb; omega)
      | (have := hidx_D_bounds a ha; have := hidx_S b hb; omega)
      | (have := hidx_D_bounds a ha; have := hidx_V b hb; omega)
      | (have := hidx_H a ha; have := hidx_S b hb; omega)
      | (have := hidx_H a ha; have := hidx_V b hb; omega)
      | (have := hidx_S a ha; have := hidx_V b hb; omega)
  · intro s t hst
    change (π.enum.symm (τ s).1).val < (π.enum.symm (τ t).1).val
    rw [hidx_D s, hidx_D t]
    omega

/-- Construct a `TRun` whose internal order on block `D` matches any prescribed `τ : Fin D.card ≃ ↥D`. -/
noncomputable def mkTRunWithDEnum (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n)
    (plan : UpstreamNumericPlan) (n3 : 3 ≤ n)
    (slot : SlotHooks K n ι L (by omega)) (dLift : GridLift K n ι L)
    (num : NumericT plan n) (nz : ∀ i : ι, ∀ t : Fin n, L i t ≠ 0)
    (D : Finset ι)
    (hD : ∀ i : ι, i ∈ D ↔ 562 * n / 1000 < slot.width i ∧ slot.FullAt (L i))
    (τ : Fin D.card ≃ ↥D) :
    { U : TRun K n ι L plan n3 slot dLift //
      U.D = D ∧
      ∀ s t, s < t → U.π.enum.symm (τ s).1 < U.π.enum.symm (τ t).1 } := by
  classical
  let V : Finset ι := Finset.univ.filter (fun i => slot.width i ≤ midR n)
  let X : Finset ι := Finset.univ.filter (fun i => midR n < slot.width i ∧ slot.width i ≤ 562 * n / 1000)
  let S0 : Finset ι := Finset.univ.filter (fun i =>
    562 * n / 1000 < slot.width i ∧ ¬ slot.FullAt (L i) ∧ SmallClosedBand n slot i)
  let H : Finset ι := Finset.univ.filter (fun i =>
    562 * n / 1000 < slot.width i ∧ ¬ slot.FullAt (L i) ∧ ¬ SmallClosedBand n slot i)
  have hXD : Disjoint X D := Finset.disjoint_left.mpr (fun i h1 h2 => by
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    have h2' := (hD i).mp h2; omega)
  have hXH : Disjoint X H := Finset.disjoint_left.mpr (fun i h1 h2 => by
    simp only [X, H, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega)
  have hXS : Disjoint X S0 := Finset.disjoint_left.mpr (fun i h1 h2 => by
    simp only [X, S0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega)
  have hXV : Disjoint X V := Finset.disjoint_left.mpr (fun i h1 h2 => by
    simp only [X, V, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega)
  have hDH : Disjoint D H := Finset.disjoint_left.mpr (fun i h1 h2 => by
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    exact h2.2.1 ((hD i).mp h1).2)
  have hDS : Disjoint D S0 := Finset.disjoint_left.mpr (fun i h1 h2 => by
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    exact h2.2.1 ((hD i).mp h1).2)
  have hDV : Disjoint D V := Finset.disjoint_left.mpr (fun i h1 h2 => by
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    have h1' := (hD i).mp h1; unfold midR at *; omega)
  have hHS : Disjoint H S0 := Finset.disjoint_left.mpr (fun i h1 h2 => by
    simp only [H, S0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h1.2.2 h2.2.2)
  have hHV : Disjoint H V := Finset.disjoint_left.mpr (fun i h1 h2 => by
    simp only [H, V, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; unfold midR at *; omega)
  have hSV : Disjoint S0 V := Finset.disjoint_left.mpr (fun i h1 h2 => by
    simp only [S0, V, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; unfold midR at *; omega)
  have hcov : X ∪ D ∪ H ∪ S0 ∪ V = Finset.univ := by
    ext i
    simp only [X, H, S0, V, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h1 : slot.width i ≤ midR n
    · exact Or.inr h1
    · by_cases h2 : slot.width i ≤ 562 * n / 1000
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, h2⟩)))
      · by_cases h3 : slot.FullAt (L i)
        · exact Or.inl (Or.inl (Or.inl (Or.inr ((hD i).mpr ⟨by omega, h3⟩))))
        · by_cases h4 : SmallClosedBand n slot i
          · exact Or.inl (Or.inr ⟨by omega, h3, h4⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨by omega, h3, h4⟩))
  obtain ⟨π, hblk, hτ⟩ :=
    mkBlockOrder X D H S0 V hXD hXH hXS hXV hDH hDS hDV hHS hHV hSV hcov τ
  exact ⟨{ num := num, nz := nz, π := π, X := X, D := D, H := H, S0 := S0, V := V,
           disj_XD := hXD, disj_XH := hXH, disj_XS := hXS, disj_XV := hXV,
           disj_DH := hDH, disj_DS := hDS, disj_DV := hDV, disj_HS := hHS,
           disj_HV := hHV, disj_SV := hSV, cover_univ := hcov,
           mem_V := fun i => by simp [V],
           mem_X := fun i => by simp [X],
           mem_D := hD,
           mem_S0 := fun i => by simp [S0],
           mem_H := fun i => by simp [H],
           order_block := hblk }, rfl, hτ⟩

/-- Construct a canonical valid `TRun` for any nonzero family `L` with a grid lift `dLift`. -/
noncomputable def mkTRun (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n)
    (plan : UpstreamNumericPlan) (n3 : 3 ≤ n)
    (slot : SlotHooks K n ι L (by omega)) (dLift : GridLift K n ι L)
    (num : NumericT plan n) (nz : ∀ i : ι, ∀ t : Fin n, L i t ≠ 0) :
    TRun K n ι L plan n3 slot dLift := by
  classical
  let D : Finset ι := Finset.univ.filter (fun i => 562 * n / 1000 < slot.width i ∧ slot.FullAt (L i))
  let τ : Fin D.card ≃ ↥D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  exact (mkTRunWithDEnum K n ι L plan n3 slot dLift num nz D (fun i => by simp [D]) τ).1

/-! ### Contract 16/25: `cross23_24` (One height, cross pairing, and `G - m = Ξ(M) - σ`) -/

/-- Summed complementary perfect pairing on any subset `E : Finset ι` between `Qi i ℓ₀` and `Qi i ℓ₁`. -/
noncomputable def unweightedPairOn {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (E : Finset ι) (ℓ₀ ℓ₁ : ℕ) (hsum : ℓ₀ + ℓ₁ = n) :
    ((i : ↥E) → slot.Qi i.1 ℓ₀) ≃ₗ[K] Module.Dual K ((i : ↥E) → slot.Qi i.1 ℓ₁) := by
  have hsub : n - ℓ₀ = ℓ₁ := by omega
  have hℓ0 : ℓ₀ ≤ n := by omega
  let e_i : ∀ i : ↥E, slot.Qi i.1 ℓ₀ ≃ₗ[K] Module.Dual K (slot.Qi i.1 ℓ₁) := fun i => by
    subst hsub
    exact slot.pair_true i.1 ℓ₀ hℓ0
  let f : ((i : ↥E) → slot.Qi i.1 ℓ₀) →ₗ[K] Module.Dual K ((i : ↥E) → slot.Qi i.1 ℓ₁) :=
    { toFun := fun x =>
        { toFun := fun y => ∑ i : ↥E, (e_i i (x i)) (y i)
          map_add' := fun y₁ y₂ => by
            simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
          map_smul' := fun c y => by
            simp only [Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }
      map_add' := fun x₁ x₂ => by
        apply LinearMap.ext
        intro y
        change (∑ i : ↥E, (e_i i (x₁ i + x₂ i)) (y i)) =
          (∑ i : ↥E, (e_i i (x₁ i)) (y i)) + (∑ i : ↥E, (e_i i (x₂ i)) (y i))
        simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        apply LinearMap.ext
        intro y
        change (∑ i : ↥E, (e_i i (c • x i)) (y i)) = c * (∑ i : ↥E, (e_i i (x i)) (y i))
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum] }
  have hinj : Function.Injective f := by
    intro x₁ x₂ hEq
    have h0 : f (x₁ - x₂) = 0 := by rw [map_sub, hEq, sub_self]
    apply sub_eq_zero.mp
    funext i₀
    rw [Pi.zero_apply]
    apply (e_i i₀).injective
    rw [map_zero]
    apply LinearMap.ext
    intro v
    let w : (i : ↥E) → slot.Qi i.1 ℓ₁ := Pi.single i₀ v
    have hval := congrArg (fun φ => φ w) h0
    change ∑ i : ↥E, (e_i i ((x₁ - x₂) i)) (w i) = 0 at hval
    rw [Finset.sum_eq_single i₀] at hval
    · simpa [w, Pi.single_eq_same] using hval
    · intro i _ hi
      simp [w, Pi.single_eq_of_ne hi]
    · intro hm; exact (hm (Finset.mem_univ i₀)).elim
  have hrank : Module.finrank K ((i : ↥E) → slot.Qi i.1 ℓ₀) =
      Module.finrank K (Module.Dual K ((i : ↥E) → slot.Qi i.1 ℓ₁)) := by
    rw [Subspace.dual_finrank_eq, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hcomp := slot.Htrue_complement i.1 ℓ₀ hℓ0
    rw [hsub] at hcomp
    exact hcomp.symm
  exact LinearEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj⟩

/-- Ambient unweighted cross pairing `unweightedPair` on all parents `Finset.univ`. -/
noncomputable def unweightedPair {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) :
    ((i : ↥(Finset.univ : Finset ι)) → slot.Qi i.1 (endDeg n .ordArm)) ≃ₗ[K]
      Module.Dual K ((i : ↥(Finset.univ : Finset ι)) → slot.Qi i.1 (endDeg n .tagArm)) :=
  unweightedPairOn slot Finset.univ (endDeg n .ordArm) (endDeg n .tagArm) U.window.ends.2.2.1

theorem unweightedPairOn_eval {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (E : Finset ι) (ℓ₀ ℓ₁ : ℕ) (hsum : ℓ₀ + ℓ₁ = n)
    (a0 a1 : EvalFamily K n ι L n2) (x : evalSpace K n a0.tagged ℓ₀) (y : evalSpace K n a1.tagged ℓ₁) :
    (unweightedPairOn slot E ℓ₀ ℓ₁ hsum
      (slot.readEval a0 E ℓ₀ (by omega) x)) (slot.readEval a1 E ℓ₁ (by omega) y) =
    ∑ i : ↥E,
      actPair K n ℓ₀ (a0.e i.1 ℓ₀ x)
        (homTransport (by omega) (diff K n ℓ₁ n (by omega) (a1.e i.1 ℓ₁ y) (term K n (L i.1)))) := by
  have hsub : n - ℓ₀ = ℓ₁ := by omega
  subst hsub
  change ∑ i : ↥E,
      (slot.pair_true i.1 ℓ₀ (by omega) (slot.readMap i.1 ℓ₀ (by omega) (a0.e i.1 ℓ₀ x)))
        (slot.readMap i.1 (n - ℓ₀) (Nat.sub_le n ℓ₀) (a1.e i.1 (n - ℓ₀) y)) = _
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact slot.pair_true_eval i.1 ℓ₀ (by omega) (a0.e i.1 ℓ₀ x) (a1.e i.1 (n - ℓ₀) y)

theorem finrank_map_of_inj {K : Type u} [Field K] {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {f : M →ₗ[K] N} (hf : Function.Injective f) (S : Submodule K M) :
    Module.finrank K (S.map f) = Module.finrank K S := by
  have hinj : Function.Injective (f.comp S.subtype) := hf.comp Subtype.val_injective
  have hrg : LinearMap.range (f.comp S.subtype) = S.map f := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← hrg]
  exact (LinearEquiv.finrank_eq (LinearEquiv.ofInjective (f.comp S.subtype) hinj)).symm

/-- Contract 16/25: `cross23_24`. Exact cross-pairing rank `d^2`, single height slack `σ ≥ 0`,
localized `X`-bound, exact identity `G n - m = Ξ(M) - σ`, and `X`-budget inequality. -/
theorem cross23_24 (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n)
    (plan : UpstreamNumericPlan) (n3 : 3 ≤ n)
    (slot : SlotHooks K n ι L (by omega)) (dLift : GridLift K n ι L)
    (U : TRun K n ι L plan n3 slot dLift) :
    let ℓ₀ := endDeg n .ordArm
    let ℓ₁ := endDeg n .tagArm
    let d := endDim n
    let B0 := slot.readEval (U.families .ordArm) Finset.univ ℓ₀ (U.end_le .ordArm)
    let B1 := slot.readEval (U.families .tagArm) Finset.univ ℓ₁ (U.end_le .tagArm)
    Module.finrank K (LinearMap.range (restrictPair (unweightedPair U)
        (LinearMap.range B0) (LinearMap.range B1))) = d ^ 2 ∧
    (d : ℝ) * U.sigma =
      (U.Hsum Finset.univ : ℝ) + (d : ℝ) ^ 2 -
        (zRank (U.families .ordArm) Finset.univ ℓ₀ (U.end_le .ordArm) : ℝ) -
        (zRank (U.families .tagArm) Finset.univ ℓ₁ (U.end_le .tagArm) : ℝ) ∧
    0 ≤ U.sigma ∧
    (d : ℝ) * U.sigma ≥
      (U.Hsum U.X : ℝ) -
        (zRank (U.families .ordArm) U.X ℓ₀ (U.end_le .ordArm) : ℝ) -
        (kRank (U.families .tagArm) U.X ℓ₁ (U.end_le .tagArm) : ℝ) ∧
    (G n : ℝ) - (Fintype.card ι : ℝ) = U.Xi Finset.univ - U.sigma ∧
    - ((U.Kend U.X + U.Tloss U.X : ℕ) : ℝ) / (d : ℝ) - U.sigma ≤
      - (U.X.card : ℝ) + (cRank (U.families .ordArm) U.X ℓ₀ (U.end_le .ordArm) : ℝ) / (d : ℝ) := by
  set ℓ₀ := endDeg n .ordArm
  set ℓ₁ := endDeg n .tagArm
  set d := endDim n
  let a0 := ordinary K n ι L (by omega)
  let a1 := marked K n ι L n3 dLift
  set B0 := slot.readEval a0 Finset.univ ℓ₀ (U.end_le .ordArm)
  set B1 := slot.readEval a1 Finset.univ ℓ₁ (U.end_le .tagArm)
  have hsum : ℓ₀ + ℓ₁ = n := U.window.ends.2.2.1
  have hd_pos : 0 < d := U.window.mass.1
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hd_eq0 : d = Cbin n ℓ₀ := rfl
  have hd_eq1 : d = Cbin n ℓ₁ := U.window.ends.2.2.2.2
  have hℓ1_bounds : 1 ≤ ℓ₁ ∧ ℓ₁ ≤ n := ⟨(U.he .tagArm).1, U.end_le .tagArm⟩
  -- Part 1: Rank of restricted cross pairing equals `d ^ 2`
  have hcross_rk : Module.finrank K (LinearMap.range (restrictPair (unweightedPair U)
      (LinearMap.range B0) (LinearMap.range B1))) = d ^ 2 := by
    let φ : evalSpace K n a0.tagged ℓ₀ →ₗ[K] Module.Dual K (evalSpace K n a1.tagged ℓ₁) :=
      B1.rangeRestrict.dualMap.comp
        ((restrictPair (unweightedPair U) (LinearMap.range B0) (LinearMap.range B1)).comp
          B0.rangeRestrict)
    have hφ_eq_rk : Module.finrank K (LinearMap.range φ) =
        Module.finrank K (LinearMap.range (restrictPair (unweightedPair U)
          (LinearMap.range B0) (LinearMap.range B1))) := by
      have hsur0 : Function.Surjective B0.rangeRestrict := fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩
      have hinj1 : Function.Injective B1.rangeRestrict.dualMap := by
        intro ψ₁ ψ₂ hEq
        ext ⟨y, hy⟩
        obtain ⟨u, hu⟩ := hy
        have h := congrArg (fun f => f u) hEq
        change ψ₁ ⟨B1 u, ⟨u, rfl⟩⟩ = ψ₂ ⟨B1 u, ⟨u, rfl⟩⟩ at h
        simpa [hu] using h
      have hrg1 : LinearMap.range
          ((restrictPair (unweightedPair U) (LinearMap.range B0) (LinearMap.range B1)).comp
            B0.rangeRestrict) =
          LinearMap.range (restrictPair (unweightedPair U) (LinearMap.range B0) (LinearMap.range B1)) := by
        rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hsur0, Submodule.map_top]
      rw [show φ = B1.rangeRestrict.dualMap.comp
          ((restrictPair (unweightedPair U) (LinearMap.range B0) (LinearMap.range B1)).comp
            B0.rangeRestrict) from rfl,
        LinearMap.range_comp, hrg1]
      exact finrank_map_of_inj hinj1 _
    let T1 : evalSpace K n a1.tagged ℓ₁ →ₗ[K] Hom K n ℓ₀ :=
      { toFun := fun u => homTransport (by omega) (targetMap a1 ℓ₁ (U.end_le .tagArm) u)
        map_add' := fun u₁ u₂ => Subtype.ext (by
          change (targetMap a1 ℓ₁ (U.end_le .tagArm) (u₁ + u₂)).1 =
            (targetMap a1 ℓ₁ (U.end_le .tagArm) u₁).1 + (targetMap a1 ℓ₁ (U.end_le .tagArm) u₂).1
          rw [map_add]; rfl)
        map_smul' := fun c u => Subtype.ext (by
          change (targetMap a1 ℓ₁ (U.end_le .tagArm) (c • u)).1 =
            c • (targetMap a1 ℓ₁ (U.end_le .tagArm) u).1
          rw [map_smul]; rfl) }
    have hφ_factor : φ = T1.dualMap.comp (pair_perfect K n ℓ₀).toLinearMap := by
      apply LinearMap.ext
      intro f
      ext u
      change (unweightedPair U (B0 f)) (B1 u) = actPair K n ℓ₀ f (T1 u)
      rw [unweightedPair, unweightedPairOn_eval]
      change ∑ i : ↥(Finset.univ : Finset ι),
          (act K n f.val.1 (act K n (a1.e i.1 ℓ₁ u).val.1 (term K n (L i.1)).1)).coeff (0 : Idx n) =
        (act K n f.val.1 (act K n (a1.π ℓ₁ u).val.1 (target K n).1)).coeff (0 : Idx n)
      have hrec := (recoverTag21 K n ι L n3 dLift ℓ₁ hℓ1_bounds u).2.1
      rw [← hrec, map_sum, MvPolynomial.coeff_sum]
      exact Finset.sum_coe_sort Finset.univ
        (fun i => (act K n f.val.1 (act K n (a1.e i ℓ₁ u).val.1 (term K n (L i)).1)).coeff (0 : Idx n))
    have hφ_rg : LinearMap.range φ = LinearMap.range T1.dualMap := by
      ext ψ
      simp only [LinearMap.mem_range]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨pair_perfect K n ℓ₀ x, ?_⟩
        exact (congrArg (fun m => m x) hφ_factor).symm
      · rintro ⟨y, rfl⟩
        refine ⟨(pair_perfect K n ℓ₀).symm y, ?_⟩
        have h := congrArg (fun m => m ((pair_perfect K n ℓ₀).symm y)) hφ_factor
        change φ ((pair_perfect K n ℓ₀).symm y) =
          T1.dualMap (pair_perfect K n ℓ₀ ((pair_perfect K n ℓ₀).symm y)) at h
        rw [LinearEquiv.apply_symm_apply] at h
        exact h
    rw [← hφ_eq_rk, hφ_rg]
    have hdual_rk : Module.finrank K (LinearMap.range T1.dualMap) =
        Module.finrank K (LinearMap.range T1) :=
      finrank_range_dualMap_eq T1
    rw [hdual_rk]
    have hT1_rk : Module.finrank K (LinearMap.range T1) =
        Module.finrank K (LinearMap.range (targetMap a1 ℓ₁ (U.end_le .tagArm))) := by
      have htr : ∃ e : Hom K n (n - ℓ₁) ≃ₗ[K] Hom K n ℓ₀, T1 = e.toLinearMap.comp (targetMap a1 ℓ₁ (U.end_le .tagArm)) := by
        have hEq : n - ℓ₁ = ℓ₀ := by omega
        refine ⟨LinearEquiv.ofEq _ _ (by rw [hEq]), ?_⟩
        apply LinearMap.ext; intro u; apply Subtype.ext; rfl
      obtain ⟨e, heq⟩ := htr
      rw [heq, LinearMap.range_comp]
      exact finrank_map_of_inj e.injective _
    rw [hT1_rk, slot.targetMap_finrank_eq a1 ℓ₁ (U.end_le .tagArm) (U.end_surjective .tagArm), ← hd_eq1]
  -- Part 2: Exact identity for `d * σ`
  have hdsigma : (d : ℝ) * U.sigma =
      (U.Hsum Finset.univ : ℝ) + (d : ℝ) ^ 2 -
        (zRank a0 Finset.univ ℓ₀ (U.end_le .ordArm) : ℝ) -
        (zRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) : ℝ) := by
    unfold TRun.sigma
    have hne : (d : ℝ) ≠ 0 := ne_of_gt hd_posR
    change (d : ℝ) * ((((U.Hsum Finset.univ + d ^ 2 : ℕ) : ℝ) -
        ((zRank a0 Finset.univ ℓ₀ (U.end_le .ordArm) +
          zRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) : ℕ) : ℝ)) / (d : ℝ)) = _
    rw [mul_div_cancel₀ _ hne]
    push_cast
    ring
  -- Part 3: `0 ≤ U.sigma` via `perfectRestrict`
  have hsigma_nn : 0 ≤ U.sigma := by
    have hpr := perfectRestrict (unweightedPair U) (LinearMap.range B0) (LinearMap.range B1)
    rw [hcross_rk] at hpr
    have hr0 : Module.finrank K (LinearMap.range B0) = zRank a0 Finset.univ ℓ₀ (U.end_le .ordArm) :=
      (slot.zRank_eq_readEval_finrank a0 Finset.univ ℓ₀ (U.end_le .ordArm)).symm
    have hr1 : Module.finrank K (LinearMap.range B1) = zRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) :=
      (slot.zRank_eq_readEval_finrank a1 Finset.univ ℓ₁ (U.end_le .tagArm)).symm
    have hV : Module.finrank K ((i : ↥(Finset.univ : Finset ι)) → slot.Qi i.1 ℓ₁) =
        U.Hsum Finset.univ := by
      rw [Module.finrank_pi_fintype]
      unfold TRun.Hsum
      rw [Finset.sum_coe_sort Finset.univ (fun i => Module.finrank K (slot.Qi i ℓ₁))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hc := slot.Htrue_complement i ℓ₀ (U.end_le .ordArm)
      have hsub : n - ℓ₀ = ℓ₁ := by omega
      rw [hsub] at hc
      exact hc
    rw [hr0, hr1, hV] at hpr
    have hprR : (zRank a0 Finset.univ ℓ₀ (U.end_le .ordArm) : ℝ) +
        (zRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) : ℝ) ≤
        (U.Hsum Finset.univ : ℝ) + (d : ℝ) ^ 2 := by exact_mod_cast hpr
    have hds_nn : 0 ≤ (d : ℝ) * U.sigma := by linarith
    exact nonneg_of_mul_nonneg_right hds_nn hd_posR
  -- Part 4: Localized `X` lower bound on `d * σ`
  have hlocal_X : (d : ℝ) * U.sigma ≥
      (U.Hsum U.X : ℝ) -
        (zRank a0 U.X ℓ₀ (U.end_le .ordArm) : ℝ) -
        (kRank a1 U.X ℓ₁ (U.end_le .tagArm) : ℝ) := by
    let E : Finset ι := Finset.univ \ U.X
    have hEX_disj : Disjoint E U.X := Finset.sdiff_disjoint
    have hEX_union : E ∪ U.X = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ U.X)
    let W1 : Submodule K (evalSpace K n a1.tagged ℓ₁) :=
      LinearMap.ker (evalMap a1 U.X ℓ₁ (U.end_le .tagArm)) ⊓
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
        have hiX : i ∈ U.X := by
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
    have hDE_dim : Module.finrank K DE + kRank a1 U.X ℓ₁ (U.end_le .tagArm) =
        kRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) := by
      let S := LinearMap.ker (targetMap a1 ℓ₁ (U.end_le .tagArm))
      have h1 := stepRank (evalMap a1 U.X ℓ₁ (U.end_le .tagArm)) S
      have h2 := stepRank B1E W1
      have h3 := stepRank (evalMap a1 Finset.univ ℓ₁ (U.end_le .tagArm)) S
      have hS_inf_X : S ⊓ LinearMap.ker (evalMap a1 U.X ℓ₁ (U.end_le .tagArm)) = W1 := inf_comm _ _
      have hW1_inf_E : W1 ⊓ LinearMap.ker B1E =
          S ⊓ LinearMap.ker (evalMap a1 Finset.univ ℓ₁ (U.end_le .tagArm)) := by
        rw [← slot.ker_evalMap_eq_ker_readEval a1 E ℓ₁ (U.end_le .tagArm)]
        ext u
        simp only [W1, S, Submodule.mem_inf, LinearMap.mem_ker, funext_iff]
        constructor
        · rintro ⟨⟨huX, huP⟩, huE⟩
          refine ⟨huP, fun ⟨i, _⟩ => ?_⟩
          have hi : i ∈ E ∪ U.X := by rw [hEX_union]; exact Finset.mem_univ i
          rcases Finset.mem_union.mp hi with hiE | hiX
          · exact huE ⟨i, hiE⟩
          · exact huX ⟨i, hiX⟩
        · rintro ⟨huP, huM⟩
          exact ⟨⟨fun ⟨i, _⟩ => huM ⟨i, Finset.mem_univ i⟩, huP⟩,
            fun ⟨i, _⟩ => huM ⟨i, Finset.mem_univ i⟩⟩
      rw [hS_inf_X] at h1
      rw [hW1_inf_E] at h2
      change _ = kRank a1 U.X ℓ₁ (U.end_le .tagArm) + _ at h1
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
        zRank a0 E ℓ₀ (U.end_le .ordArm) + zRank a0 U.X ℓ₀ (U.end_le .ordArm) := by
      rw [← hEX_union]
      exact zRank_subadditive a0 E U.X ℓ₀ (U.end_le .ordArm)
    have hH_split : U.Hsum Finset.univ = U.Hsum E + U.Hsum U.X := by
      unfold TRun.Hsum
      rw [← hEX_union, Finset.sum_union hEX_disj]
    have hz1_eq : zRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) =
        kRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) + d ^ 2 := by
      have hkc := (contact_eq a1 Finset.univ ℓ₁ (U.end_le .tagArm)).1
      have hRc := slot.RRank_add_cRank_eq a1 Finset.univ ℓ₁ (U.end_le .tagArm) (U.end_surjective .tagArm)
      have hR0 : RRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) = 0 := U.end_recover_zero .tagArm
      rw [hR0, zero_add, ← hd_eq1] at hRc
      omega
    have hnat_ineq : U.Hsum U.X + zRank a0 Finset.univ ℓ₀ (U.end_le .ordArm) +
        zRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) ≤
        U.Hsum Finset.univ + d ^ 2 + zRank a0 U.X ℓ₀ (U.end_le .ordArm) +
          kRank a1 U.X ℓ₁ (U.end_le .tagArm) := by
      omega
    have hreal_ineq : (U.Hsum U.X : ℝ) + (zRank a0 Finset.univ ℓ₀ (U.end_le .ordArm) : ℝ) +
        (zRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) : ℝ) ≤
        (U.Hsum Finset.univ : ℝ) + (d : ℝ) ^ 2 +
          (zRank a0 U.X ℓ₀ (U.end_le .ordArm) : ℝ) +
          (kRank a1 U.X ℓ₁ (U.end_le .tagArm) : ℝ) := by exact_mod_cast hnat_ineq
    linarith
  -- Part 5: `G n - m = Ξ(M) - σ`
  have hGm : (G n : ℝ) - (Fintype.card ι : ℝ) = U.Xi Finset.univ - U.sigma := by
    have hsrc_sum :
        (∑ α : ArmT, ∑ j ∈ (armSources n α).attach,
          (cRank (U.families α) Finset.univ j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ)) =
        (G n : ℝ) - (d : ℝ) := by
      have hterm : ∀ α : ArmT,
          (∑ j ∈ (armSources n α).attach,
            (cRank (U.families α) Finset.univ j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ)) =
          ∑ j ∈ armSources n α, (Cbin n j : ℝ) := by
        intro α
        have hpt : ∀ j ∈ (armSources n α).attach,
            (cRank (U.families α) Finset.univ j.1 (U.arm_le α j.2) : ℝ) / (Cbin n j.1 : ℝ) =
            (Cbin n j.1 : ℝ) := by
          intro j _
          have hRc := slot.RRank_add_cRank_eq (U.families α) Finset.univ j.1
            (U.arm_le α j.2) (U.arm_surjective α j.2)
          have hR0 := U.arm_recover_zero α j.2
          have hc_eq : cRank (U.families α) Finset.univ j.1 (U.arm_le α j.2) = (Cbin n j.1) ^ 2 := by
            omega
          rw [hc_eq]
          have hpos : (0 : ℝ) < (Cbin n j.1 : ℝ) := by
            exact_mod_cast Nat.choose_pos (U.arm_le α j.2)
          push_cast
          rw [sq, mul_div_cancel_right₀ _ (ne_of_gt hpos)]
        rw [Finset.sum_congr rfl hpt]
        exact Finset.sum_attach (armSources n α) (fun j => (Cbin n j : ℝ))
      simp_rw [hterm]
      have hmass := U.window.mass.2.2
      have hmassR : (∑ α : ArmT, ∑ j ∈ armSources n α, (Cbin n j : ℝ)) + (d : ℝ) = (G n : ℝ) := by
        exact_mod_cast hmass
      linarith
    have hz0_eq : zRank a0 Finset.univ ℓ₀ (U.end_le .ordArm) =
        kRank a0 Finset.univ ℓ₀ (U.end_le .ordArm) + d ^ 2 := by
      have hkc := (contact_eq a0 Finset.univ ℓ₀ (U.end_le .ordArm)).1
      have hRc := slot.RRank_add_cRank_eq a0 Finset.univ ℓ₀ (U.end_le .ordArm) (U.end_surjective .ordArm)
      have hR0 : RRank a0 Finset.univ ℓ₀ (U.end_le .ordArm) = 0 := U.end_recover_zero .ordArm
      rw [hR0, zero_add, ← hd_eq0] at hRc
      omega
    have hz1_eq : zRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) =
        kRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) + d ^ 2 := by
      have hkc := (contact_eq a1 Finset.univ ℓ₁ (U.end_le .tagArm)).1
      have hRc := slot.RRank_add_cRank_eq a1 Finset.univ ℓ₁ (U.end_le .tagArm) (U.end_surjective .tagArm)
      have hR0 : RRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) = 0 := U.end_recover_zero .tagArm
      rw [hR0, zero_add, ← hd_eq1] at hRc
      omega
    have hKend_M : U.Kend Finset.univ =
        kRank a0 Finset.univ ℓ₀ (U.end_le .ordArm) +
        kRank a1 Finset.univ ℓ₁ (U.end_le .tagArm) := by
      unfold TRun.Kend; exact sum_armT _
    have hTloss_M : (U.Tloss Finset.univ : ℝ) = (d : ℝ) * (Fintype.card ι : ℝ) - (U.Hsum Finset.univ : ℝ) := by
      have hle := U.Hsum_le_mul Finset.univ
      have hnat : U.Tloss Finset.univ + U.Hsum Finset.univ = d * (Finset.univ : Finset ι).card :=
        Nat.sub_add_cancel hle
      rw [Finset.card_univ] at hnat
      have hR : (U.Tloss Finset.univ : ℝ) + (U.Hsum Finset.univ : ℝ) = (d : ℝ) * (Fintype.card ι : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hXi_M : U.Xi Finset.univ =
        (G n : ℝ) - (d : ℝ) - ((U.Kend Finset.univ : ℝ) + (U.Tloss Finset.univ : ℝ)) / (d : ℝ) := by
      unfold TRun.Xi
      rw [hsrc_sum]
      push_cast
      rfl
    have hsigma_M : U.sigma =
        ((U.Hsum Finset.univ : ℝ) - (U.Kend Finset.univ : ℝ) - (d : ℝ) ^ 2) / (d : ℝ) := by
      have hne : (d : ℝ) ≠ 0 := ne_of_gt hd_posR
      apply mul_left_cancel₀ hne
      rw [hdsigma, mul_div_cancel₀ _ hne, hz0_eq, hz1_eq, hKend_M]
      push_cast
      ring
    rw [hXi_M, hsigma_M, hTloss_M]
    field_simp [ne_of_gt hd_posR]
    ring
  -- Part 6: `-(K_end(X) + T(X))/d - σ ≤ -|X| + c^0_{ℓ₀}(X)/d`
  have hX_budget :
      - ((U.Kend U.X + U.Tloss U.X : ℕ) : ℝ) / (d : ℝ) - U.sigma ≤
        - (U.X.card : ℝ) + (cRank a0 U.X ℓ₀ (U.end_le .ordArm) : ℝ) / (d : ℝ) := by
    have hKend_X : U.Kend U.X =
        kRank a0 U.X ℓ₀ (U.end_le .ordArm) + kRank a1 U.X ℓ₁ (U.end_le .tagArm) := by
      unfold TRun.Kend; exact sum_armT _
    have hTloss_X : (U.Tloss U.X : ℝ) = (d : ℝ) * (U.X.card : ℝ) - (U.Hsum U.X : ℝ) := by
      have hle := U.Hsum_le_mul U.X
      have hnat : U.Tloss U.X + U.Hsum U.X = d * U.X.card := Nat.sub_add_cancel hle
      have hR : (U.Tloss U.X : ℝ) + (U.Hsum U.X : ℝ) = (d : ℝ) * (U.X.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hkc0 : zRank a0 U.X ℓ₀ (U.end_le .ordArm) =
        kRank a0 U.X ℓ₀ (U.end_le .ordArm) + cRank a0 U.X ℓ₀ (U.end_le .ordArm) :=
      ((contact_eq a0 U.X ℓ₀ (U.end_le .ordArm)).1).symm
    have hmul_ineq : (d : ℝ) * (- ((U.Kend U.X + U.Tloss U.X : ℕ) : ℝ) / (d : ℝ) - U.sigma) ≤
        (d : ℝ) * (- (U.X.card : ℝ) + (cRank a0 U.X ℓ₀ (U.end_le .ordArm) : ℝ) / (d : ℝ)) := by
      have hne : (d : ℝ) ≠ 0 := ne_of_gt hd_posR
      have hL : (d : ℝ) * (- ((U.Kend U.X + U.Tloss U.X : ℕ) : ℝ) / (d : ℝ) - U.sigma) =
          - ((U.Kend U.X : ℝ) + (U.Tloss U.X : ℝ)) - (d : ℝ) * U.sigma := by
        push_cast; field_simp [hne]
      have hR : (d : ℝ) * (- (U.X.card : ℝ) + (cRank a0 U.X ℓ₀ (U.end_le .ordArm) : ℝ) / (d : ℝ)) =
          - (d : ℝ) * (U.X.card : ℝ) + (cRank a0 U.X ℓ₀ (U.end_le .ordArm) : ℝ) := by
        field_simp [hne]
      rw [hL, hR, hTloss_X, hKend_X]
      rw [hkc0] at hlocal_X
      push_cast at hlocal_X ⊢
      linarith
    exact le_of_mul_le_mul_left hmul_ineq hd_posR
  exact ⟨hcross_rk, hdsigma, hsigma_nn, hlocal_X, hGm, hX_budget⟩

/-! ### Contract 17/25: `positionT` (Trace-loss telescoping, nonnegativity, and `Λ_{α,i} ≤ 100 n^2 P_i^tr`) -/

/-- Contract 17/25: `positionT`. For every `i ∈ U.H`, exact band telescoping of `P_i^tr`,
nonnegativity `P_i^tr ≥ 0`, and per-arm extremality bound `Λ_{α, i} ≤ 100 n^2 P_i^tr`. -/
theorem positionT (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n)
    (plan : UpstreamNumericPlan) (n3 : 3 ≤ n)
    (slot : SlotHooks K n ι L (by omega)) (dLift : GridLift K n ι L)
    (hooks : GrowthAndMarkHooks K n ι L (by omega) plan slot)
    (U : TRun K n ι L plan n3 slot dLift) (i : ι) (hi : i ∈ U.H) :
    U.P_tr i = entranceLoss n slot i +
      (∑ α : ArmT, ∑ j ∈ (bandSources n α).attach,
        (liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
            (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .inRoot +
          liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
            (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .outRoot) / 2) ∧
    0 ≤ U.P_tr i ∧
    ∀ α : ArmT, U.LambdaAt α i ≤ 100 * (n : ℝ) ^ 2 * U.P_tr i := by
  have hi_spec := (U.mem_H i).mp hi
  have hw_i : 562 * n / 1000 < slot.width i := hi_spec.1
  have hns_i : ¬ SmallClosedBand n slot i := hi_spec.2.2
  have hnz_i : ∀ t : Fin n, L i t ≠ 0 := U.nz i
  have hnot_mem : i ∉ U.π.beforeEl i := U.π.not_mem_beforeEl i
  have hd_pos : (0 : ℝ) < (endDim n : ℝ) := by exact_mod_cast U.window.mass.1
  -- Step 1: Exact band telescoping identity for `P_i^tr`
  have htele :
      U.P_tr i = entranceLoss n slot i +
        (∑ α : ArmT, ∑ j ∈ (bandSources n α).attach,
          (liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
              (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .inRoot +
            liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
              (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .outRoot) / 2) := by
    let radAvg : ℕ → ℝ := fun j =>
      ((slot.innerDim i j + slot.outerDim i j : ℕ) : ℝ) / (2 * (Cbin n j : ℝ))
    have hdiff_arm : ∀ α : ArmT,
        (∑ j ∈ (bandSources n α).attach,
          (liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
              (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .inRoot +
            liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
              (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .outRoot) / 2) -
        (∑ j ∈ (bandSources n α).attach,
          U.gInc α (U.π.beforeEl i) i j.1 (U.arm_add2_le α (Finset.mem_filter.mp j.2).1)) =
        radAvg (endDeg n α) - radAvg (headDeg n α) := by
      intro α
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ j ∈ (bandSources n α).attach,
          (liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
              (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .inRoot +
            liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
              (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .outRoot) / 2 -
          U.gInc α (U.π.beforeEl i) i j.1 (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) =
          radAvg (j.1 + 2) - radAvg j.1 := by
        intro j _
        unfold liftedDelta liftedDensity TRun.gInc SlotHooks.rootDim radAvg
        push_cast
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_attach (bandSources n α) (fun j => radAvg (j + 2) - radAvg j)]
      exact sum_bandSources_telescope n U.window α radAvg
    have hsum_diff :
        (∑ α : ArmT, ∑ j ∈ (bandSources n α).attach,
          (liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
              (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .inRoot +
            liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
              (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .outRoot) / 2) -
        (∑ α : ArmT, ∑ j ∈ (bandSources n α).attach,
          U.gInc α (U.π.beforeEl i) i j.1 (U.arm_add2_le α (Finset.mem_filter.mp j.2).1)) =
        (1 - (slot.Htrue i (endDeg n .ordArm) : ℝ) / (endDim n : ℝ)) - entranceLoss n slot i := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun α _ => hdiff_arm α),
        Finset.sum_sub_distrib]
      have hhead : ∑ α : ArmT, radAvg (headDeg n α) = entranceLoss n slot i := rfl
      rw [hhead]
      congr 1
      rw [sum_armT]
      unfold radAvg
      have hd0 : Cbin n (endDeg n .ordArm) = endDim n := rfl
      have hd1 : Cbin n (endDeg n .tagArm) = endDim n := U.window.ends.2.2.2.2.symm
      rw [hd0, hd1]
      have her := slot.endpointRoots i (endDeg n .ordArm) (endDeg n .tagArm) U.window.ends.2.2.1
      rw [hd0] at her
      have hne : (endDim n : ℝ) ≠ 0 := ne_of_gt hd_pos
      field_simp [hne] at her ⊢
      linarith
    unfold TRun.P_tr
    linarith
  -- Step 2: Check validity of `U.families α` at every band source `j` and `j + 2`
  have hvalid_band : ∀ (α : ArmT) (j : ℕ) (hj : j ∈ bandSources n α),
      (U.families α).valid j ∧ (U.families α).valid (j + 2) := by
    intro α j hj
    have hj_arm : j ∈ armSources n α := (Finset.mem_filter.mp hj).1
    refine ⟨U.arm_valid α hj_arm, ?_⟩
    have hj2_le : j + 2 ≤ n := U.arm_add2_le α hj_arm
    cases α with
    | ordArm => exact hj2_le
    | tagArm => exact ⟨by omega, hj2_le⟩
  have hB_nn : 0 ≤ entranceLoss n slot i := by
    unfold entranceLoss
    exact Finset.sum_nonneg (fun α _ => by positivity)
  have hstep := fun (α : ArmT) (j : ℕ) (hj : j ∈ bandSources n α) (ρ : RootSide) =>
    hooks.growth43_step U.window U.loc i hnz_i hw_i hns_i α j hj
      (U.arm_add2_le α (Finset.mem_filter.mp hj).1) (U.π.beforeEl i) hnot_mem
      (U.families α) (hvalid_band α j hj).1 (hvalid_band α j hj).2 ρ
  -- Step 3: Split coarse vs fine branch on `B_i = entranceLoss n slot i`
  by_cases hcoarse : (n : ℝ) ^ (-(1 : ℝ) / 8) ≤ entranceLoss n slot i
  · -- Coarse branch: `P_i^tr ≥ B_i / 2 ≥ n^(-1/8) / 2`
    have hdelta_ge : ∀ (α : ArmT) (j : ℕ) (hj : j ∈ bandSources n α),
        - plan.C_big * Real.log (n : ℝ) / (n : ℝ) ≤
          (liftedDelta slot (U.families α) (U.π.beforeEl i) i j
              (U.arm_add2_le α (Finset.mem_filter.mp hj).1) .inRoot +
            liftedDelta slot (U.families α) (U.π.beforeEl i) i j
              (U.arm_add2_le α (Finset.mem_filter.mp hj).1) .outRoot) / 2 := by
      intro α j hj
      have h1 := (hstep α j hj .inRoot).1 hcoarse
      have h2 := (hstep α j hj .outRoot).1 hcoarse
      linarith
    have hsum_ge :
        - (((bandSources n .ordArm).card + (bandSources n .tagArm).card : ℕ) : ℝ) *
            (plan.C_big * Real.log (n : ℝ) / (n : ℝ)) ≤
        ∑ α : ArmT, ∑ j ∈ (bandSources n α).attach,
          (liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
              (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .inRoot +
            liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
              (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .outRoot) / 2 := by
      have harm : ∀ α : ArmT,
          - ((bandSources n α).card : ℝ) * (plan.C_big * Real.log (n : ℝ) / (n : ℝ)) ≤
          ∑ j ∈ (bandSources n α).attach,
            (liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
                (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .inRoot +
              liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
                (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .outRoot) / 2 := by
        intro α
        calc - ((bandSources n α).card : ℝ) * (plan.C_big * Real.log (n : ℝ) / (n : ℝ))
            = ∑ _j ∈ (bandSources n α).attach, (- plan.C_big * Real.log (n : ℝ) / (n : ℝ)) := by
                rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum (fun j _ => hdelta_ge α j.1 j.2)
      rw [sum_armT]
      have h0 := harm .ordArm
      have h1 := harm .tagArm
      push_cast
      linarith
    have hcards_le : (((bandSources n .ordArm).card + (bandSources n .tagArm).card : ℕ) : ℝ) ≤
        (uRad n : ℝ) := by exact_mod_cast bandSources_card_sum_le_uRad n U.window
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hcoeff_nn : 0 ≤ plan.C_big * Real.log (n : ℝ) / (n : ℝ) := by
      have := plan.hC_big; positivity
    have habsorb := U.loc.coarse_absorb
    have hloss_le : (((bandSources n .ordArm).card + (bandSources n .tagArm).card : ℕ) : ℝ) *
        (plan.C_big * Real.log (n : ℝ) / (n : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ) / 8) / 2 := by
      calc (((bandSources n .ordArm).card + (bandSources n .tagArm).card : ℕ) : ℝ) *
            (plan.C_big * Real.log (n : ℝ) / (n : ℝ))
          ≤ (uRad n : ℝ) * (plan.C_big * Real.log (n : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcards_le hcoeff_nn
        _ = (uRad n : ℝ) * plan.C_big * Real.log (n : ℝ) / (n : ℝ) := by ring
        _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 8) / 2 := habsorb
    have hP_ge : (n : ℝ) ^ (-(1 : ℝ) / 8) / 2 ≤ U.P_tr i := by linarith
    have hP_nn : 0 ≤ U.P_tr i := le_trans (by positivity) hP_ge
    refine ⟨htele, hP_nn, fun α => ?_⟩
    -- Every summand of `LambdaAt α i` is `≤ 1`, so `LambdaAt α i ≤ 2 ≤ 50 n^(15/8) ≤ 100 n^2 P_i^tr`
    have hLam_le2 : U.LambdaAt α i ≤ 2 := by
      unfold TRun.LambdaAt
      have hCp_pos : (0 : ℝ) < (Cbin n (lastSrc n α) : ℝ) := by
        exact_mod_cast Nat.choose_pos (U.last_le α)
      have hv_le : vInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α) ≤
          Cbin n (lastSrc n α) :=
        slot.vInc_le_Cbin (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α)
      have hb_le : bInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α) ≤
          Cbin n (lastSrc n α) :=
        slot.bInc_le_Cbin (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α)
      have hmin1 : 2 * min (vInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α))
          (Cbin n (lastSrc n α) - vInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α)) ≤
          Cbin n (lastSrc n α) := by omega
      have hmin2 : 2 * min (bInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α))
          (Cbin n (lastSrc n α) - bInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α)) ≤
          Cbin n (lastSrc n α) := by omega
      have hpart1 : ((min (vInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α))
            (Cbin n (lastSrc n α) - vInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α)) +
          min (bInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α))
            (Cbin n (lastSrc n α) - bInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α)) : ℕ) : ℝ) /
          (Cbin n (lastSrc n α) : ℝ) ≤ 1 := by
        rw [div_le_one hCp_pos]
        exact_mod_cast (show _ ≤ Cbin n (lastSrc n α) by omega)
      have hpart2 : (if i ∈ U.lowSet α then
            (bInc (U.families α) (U.π.beforeEl i) i (endDeg n α) (U.end_le α) : ℝ) / (endDim n : ℝ)
          else 0) ≤ 1 := by
        split_ifs
        · rw [div_le_one hd_pos]
          have hbl := slot.bInc_le_Cbin (U.families α) (U.π.beforeEl i) i (endDeg n α) (U.end_le α)
          have hd_eq : Cbin n (endDeg n α) = endDim n := by
            cases α
            · rfl
            · exact U.window.ends.2.2.2.2.symm
          rw [hd_eq] at hbl
          exact_mod_cast hbl
        · norm_num
      linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 8) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]
      exact Real.one_le_rpow hn1 (by norm_num)
    have hsq_eq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hsq_eq] at hpow_ge1
    calc U.LambdaAt α i ≤ 2 := hLam_le2
      _ ≤ 50 * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by nlinarith
      _ = 100 * (n : ℝ) ^ 2 * ((n : ℝ) ^ (-(1 : ℝ) / 8) / 2) := by ring
      _ ≤ 100 * (n : ℝ) ^ 2 * U.P_tr i := by gcongr
  · -- Fine branch: `B_i < n^(-1/8)`
    push Not at hcoarse
    let B_i : ℝ := entranceLoss n slot i
    let corr : ArmT → ℕ → RootSide → ℝ := fun α j ρ =>
      if hj : j ∈ bandSources n α then
        liftedDelta slot (U.families α) (U.π.beforeEl i) i j
          (U.arm_add2_le α (Finset.mem_filter.mp hj).1) ρ + B_i / (n : ℝ) ^ 2
      else 0
    have hcorr_eq : ∀ (α : ArmT) (j : ℕ) (hj : j ∈ bandSources n α) (ρ : RootSide),
        corr α j ρ = liftedDelta slot (U.families α) (U.π.beforeEl i) i j
          (U.arm_add2_le α (Finset.mem_filter.mp hj).1) ρ + B_i / (n : ℝ) ^ 2 := fun α j hj ρ => by
      simp only [corr, hj, ↓reduceDIte]
    have hcorr_ge : ∀ (α : ArmT) (j : ℕ) (hj : j ∈ bandSources n α) (ρ : RootSide),
        muHat (liftedDensity slot (U.families α) (U.π.beforeEl i) i j
          (U.arm_le α (Finset.mem_filter.mp hj).1) ρ) / (2 * (n : ℝ) ^ 2) ≤ corr α j ρ := by
      intro α j hj ρ
      have h := (hstep α j hj ρ).2 hcoarse
      rw [hcorr_eq α j hj ρ]
      unfold B_i
      linarith
    have hdens_bounds : ∀ (α : ArmT) (j : ℕ) (hj : j ∈ bandSources n α) (ρ : RootSide),
        0 ≤ liftedDensity slot (U.families α) (U.π.beforeEl i) i j
              (U.arm_le α (Finset.mem_filter.mp hj).1) ρ ∧
        liftedDensity slot (U.families α) (U.π.beforeEl i) i j
              (U.arm_le α (Finset.mem_filter.mp hj).1) ρ ≤ 1 := by
      intro α j hj ρ
      have hjle : j ≤ n := U.arm_le α (Finset.mem_filter.mp hj).1
      have hCj_pos : (0 : ℝ) < (Cbin n j : ℝ) := by exact_mod_cast Nat.choose_pos hjle
      unfold liftedDensity
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hCj_pos]
      have hv_le : vInc (U.families α) (U.π.beforeEl i) i j hjle ≤ slot.Htrue i j :=
        slot.vInc_le_Htrue (U.families α) (U.π.beforeEl i) i j hjle
      cases ρ with
      | inRoot =>
        have hin := slot.innerDim_eq i j hjle
        have hphi := slot.phiDim_le_Cbin i j hjle
        unfold SlotHooks.rootDim SlotHooks.Htrue SlotHooks.phiDim at *
        exact_mod_cast (show vInc (U.families α) (U.π.beforeEl i) i j hjle + slot.innerDim i j ≤ Cbin n j by omega)
      | outRoot =>
        have hout := slot.outerDim_eq i j hjle
        have hHc := slot.Htrue_complement i j hjle
        have hHphi := slot.Htrue_le_phiDim i (n - j) (Nat.sub_le n j)
        unfold SlotHooks.rootDim SlotHooks.Htrue SlotHooks.phiDim at *
        exact_mod_cast (show vInc (U.families α) (U.π.beforeEl i) i j hjle + slot.outerDim i j ≤ Cbin n j by omega)
    have hcorr_nn : ∀ (α : ArmT) (j : ℕ) (hj : j ∈ bandSources n α) (ρ : RootSide),
        0 ≤ corr α j ρ := fun α j hj ρ =>
      le_trans (div_nonneg (muHat_nonneg (hdens_bounds α j hj ρ).1 (hdens_bounds α j hj ρ).2)
        (by positivity)) (hcorr_ge α j hj ρ)
    -- Total `A * B_i / n^2 ≤ B_i / 2` since `A ≤ uRad n ≤ midR n ≤ n^2 / 2`
    have hA_le : (((bandSources n .ordArm).card + (bandSources n .tagArm).card : ℕ) : ℝ) ≤
        (n : ℝ) ^ 2 / 2 := by
      have h1 : (bandSources n .ordArm).card + (bandSources n .tagArm).card ≤ uRad n :=
        bandSources_card_sum_le_uRad n U.window
      have h2 : uRad n ≤ midR n := U.window.radii.2.2
      have h3 : 2 * midR n ≤ n := by unfold midR; omega
      have h4 : n ≤ n * n := Nat.le_mul_self n
      have hnat : 2 * ((bandSources n .ordArm).card + (bandSources n .tagArm).card) ≤ n * n := by
        omega
      have hR : 2 * (((bandSources n .ordArm).card + (bandSources n .tagArm).card : ℕ) : ℝ) ≤
          (n : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast hnat
      linarith
    have hP_decomp :
        U.P_tr i = (B_i - (((bandSources n .ordArm).card + (bandSources n .tagArm).card : ℕ) : ℝ) *
            (B_i / (n : ℝ) ^ 2)) +
          ∑ α : ArmT, ∑ j ∈ bandSources n α,
            (corr α j .inRoot + corr α j .outRoot) / 2 := by
      rw [htele]
      have hsum_shift :
          (∑ α : ArmT, ∑ j ∈ bandSources n α,
            (corr α j .inRoot + corr α j .outRoot) / 2) =
          (∑ α : ArmT, ∑ j ∈ (bandSources n α).attach,
            (liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
                (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .inRoot +
              liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
                (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .outRoot) / 2) +
          (((bandSources n .ordArm).card + (bandSources n .tagArm).card : ℕ) : ℝ) *
            (B_i / (n : ℝ) ^ 2) := by
        have harm : ∀ α : ArmT,
            (∑ j ∈ bandSources n α,
              (corr α j .inRoot + corr α j .outRoot) / 2) =
            (∑ j ∈ (bandSources n α).attach,
              (liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
                  (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .inRoot +
                liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
                  (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .outRoot) / 2) +
            ((bandSources n α).card : ℝ) * (B_i / (n : ℝ) ^ 2) := by
          intro α
          rw [← Finset.sum_attach (bandSources n α) (fun j => (corr α j .inRoot + corr α j .outRoot) / 2)]
          have hpt : ∀ j ∈ (bandSources n α).attach,
              (corr α j.1 .inRoot + corr α j.1 .outRoot) / 2 =
              (liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
                  (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .inRoot +
                liftedDelta slot (U.families α) (U.π.beforeEl i) i j.1
                  (U.arm_add2_le α (Finset.mem_filter.mp j.2).1) .outRoot) / 2 +
              B_i / (n : ℝ) ^ 2 := fun j _ => by
            rw [hcorr_eq α j.1 j.2 .inRoot, hcorr_eq α j.1 j.2 .outRoot]; ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_attach, nsmul_eq_mul]
        rw [sum_armT, sum_armT, harm .ordArm, harm .tagArm]
        push_cast
        ring
      rw [hsum_shift]
      ring
    have hB_half : B_i / 2 ≤
        B_i - (((bandSources n .ordArm).card + (bandSources n .tagArm).card : ℕ) : ℝ) *
          (B_i / (n : ℝ) ^ 2) := by
      have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hmul : (((bandSources n .ordArm).card + (bandSources n .tagArm).card : ℕ) : ℝ) *
          (B_i / (n : ℝ) ^ 2) ≤ ((n : ℝ) ^ 2 / 2) * (B_i / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hA_le (by positivity)
      have hcan : ((n : ℝ) ^ 2 / 2) * (B_i / (n : ℝ) ^ 2) = B_i / 2 := by
        field_simp [ne_of_gt hn2_pos]
      linarith
    have hsum_corr_nn :
        0 ≤ ∑ α : ArmT, ∑ j ∈ bandSources n α,
          (corr α j .inRoot + corr α j .outRoot) / 2 :=
      Finset.sum_nonneg (fun α _ => Finset.sum_nonneg (fun j hj => by
        have h1 := hcorr_nn α j hj .inRoot
        have h2 := hcorr_nn α j hj .outRoot
        linarith))
    have hB_le_2P : B_i / 2 ≤ U.P_tr i := by linarith
    have hP_nn : 0 ≤ U.P_tr i := le_trans (by linarith) hB_le_2P
    -- Individual arrow bounds: `corr α j .inRoot ≤ 2 * U.P_tr i`
    have hcorr_le_2P : ∀ (α : ArmT) (j : ℕ) (hj : j ∈ bandSources n α),
        corr α j .inRoot ≤ 2 * U.P_tr i := by
      intro α j hj
      have h1 : (corr α j .inRoot + corr α j .outRoot) / 2 ≤
          ∑ k ∈ bandSources n α, (corr α k .inRoot + corr α k .outRoot) / 2 :=
        Finset.single_le_sum
          (f := fun k => (corr α k .inRoot + corr α k .outRoot) / 2)
          (fun k hk => by
            have := hcorr_nn α k hk .inRoot; have := hcorr_nn α k hk .outRoot; linarith)
          hj
      have h2 : (∑ k ∈ bandSources n α, (corr α k .inRoot + corr α k .outRoot) / 2) ≤
          ∑ β : ArmT, ∑ k ∈ bandSources n β, (corr β k .inRoot + corr β k .outRoot) / 2 :=
        Finset.single_le_sum
          (f := fun β => ∑ k ∈ bandSources n β, (corr β k .inRoot + corr β k .outRoot) / 2)
          (fun β _ => Finset.sum_nonneg (fun k hk => by
            have := hcorr_nn β k hk .inRoot; have := hcorr_nn β k hk .outRoot; linarith))
          (Finset.mem_univ α)
      have hterm_le := le_trans h1 h2
      have h0 : 0 ≤ corr α j .outRoot := hcorr_nn α j hj .outRoot
      linarith
    have hdelta_abs : ∀ (α : ArmT) (j : ℕ) (hj : j ∈ bandSources n α),
        |liftedDelta slot (U.families α) (U.π.beforeEl i) i j
          (U.arm_add2_le α (Finset.mem_filter.mp hj).1) .inRoot| ≤ 3 * U.P_tr i := by
      intro α j hj
      have hc1 := hcorr_nn α j hj .inRoot
      have hc2 := hcorr_le_2P α j hj
      have hBn2_le : B_i / (n : ℝ) ^ 2 ≤ 2 * U.P_tr i := by
        have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
          nlinarith
        calc B_i / (n : ℝ) ^ 2 ≤ B_i / 1 := div_le_div_of_nonneg_left hB_nn (by norm_num) hn2_ge1
          _ = B_i := div_one _
          _ ≤ 2 * U.P_tr i := by linarith
      have hBn2_nn : 0 ≤ B_i / (n : ℝ) ^ 2 := by positivity
      rw [hcorr_eq α j hj .inRoot] at hc1 hc2
      rw [abs_le]
      constructor <;> linarith
    have hmu_le : ∀ (α : ArmT) (j : ℕ) (hj : j ∈ bandSources n α),
        muHat (liftedDensity slot (U.families α) (U.π.beforeEl i) i j
          (U.arm_le α (Finset.mem_filter.mp hj).1) .inRoot) ≤ 4 * (n : ℝ) ^ 2 * U.P_tr i := by
      intro α j hj
      have h1 := le_trans (hcorr_ge α j hj .inRoot) (hcorr_le_2P α j hj)
      have hpos : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
      have h2 := (div_le_iff₀ hpos).mp h1
      linarith
    refine ⟨htele, hP_nn, fun α => ?_⟩
    -- Combine the last two arrows `p_α - 2 → p_α → ℓ_α` with `lowSide`
    set p := lastSrc n α
    set ℓ := endDeg n α
    have hp_mem : p ∈ bandSources n α := mem_bandSources_lastSrc n U.window α
    have hp2_mem : p - 2 ∈ bandSources n α := mem_bandSources_prevSrc n U.window α
    have hp_le : p ≤ n := U.last_le α
    have h2p_le : 2 * p ≤ n := by have := (U.window.last α).2.2.2.2; unfold midR at *; omega
    have hCp_pos : 0 < Cbin n p := Nat.choose_pos hp_le
    have hCp_posR : (0 : ℝ) < (Cbin n p : ℝ) := by exact_mod_cast hCp_pos
    have hv_leH := slot.vInc_le_Htrue (U.families α) (U.π.beforeEl i) i p hp_le
    have hb_leH := slot.bInc_le_Htrue (U.families α) (U.π.beforeEl i) i p hp_le
    have hlow_v := slot.lowSide i p hp_le h2p_le hnz_i
      (vInc (U.families α) (U.π.beforeEl i) i p hp_le) hv_leH
    have hlow_b := slot.lowSide i p hp_le h2p_le hnz_i
      (bInc (U.families α) (U.π.beforeEl i) i p hp_le) hb_leH
    -- Term 1: `min(v_ip, C_p - v_ip) / C_p = muHat(v_ip / C_p) ≤ 8 n^2 P_i^tr`
    have hterm1 :
        ((min (vInc (U.families α) (U.π.beforeEl i) i p hp_le)
              (Cbin n p - vInc (U.families α) (U.π.beforeEl i) i p hp_le) : ℕ) : ℝ) /
          (Cbin n p : ℝ) ≤ 8 * (n : ℝ) ^ 2 * U.P_tr i := by
      rw [← muHat_of_nat_div _ _ hCp_pos (slot.vInc_le_Cbin _ _ _ _ _)]
      have h1 : muHat ((vInc (U.families α) (U.π.beforeEl i) i p hp_le : ℝ) / (Cbin n p : ℝ)) ≤
          2 * muHat (liftedDensity slot (U.families α) (U.π.beforeEl i) i p hp_le .inRoot) :=
        hlow_v.2
      have h2 := hmu_le α p hp_mem
      linarith
    -- Term 2: `min(b_ip, C_p - b_ip) / C_p = muHat(b_ip / C_p) ≤ (8 n^2 + 6) P_i^tr`
    have hterm2 :
        ((min (bInc (U.families α) (U.π.beforeEl i) i p hp_le)
              (Cbin n p - bInc (U.families α) (U.π.beforeEl i) i p hp_le) : ℕ) : ℝ) /
          (Cbin n p : ℝ) ≤ (8 * (n : ℝ) ^ 2 + 6) * U.P_tr i := by
      rw [← muHat_of_nat_div _ _ hCp_pos (slot.bInc_le_Cbin _ _ _ _ _)]
      let yp : ℝ := ((bInc (U.families α) (U.π.beforeEl i) i p hp_le + slot.innerDim i p : ℕ) : ℝ) /
        (Cbin n p : ℝ)
      let xp2 : ℝ := liftedDensity slot (U.families α) (U.π.beforeEl i) i (p - 2)
        (U.arm_le α (Finset.mem_filter.mp hp2_mem).1) .inRoot
      have hp2_add : p - 2 + 2 = p := by have := (U.window.last α).2.1; omega
      have hyp_eq : yp - xp2 =
          liftedDelta slot (U.families α) (U.π.beforeEl i) i (p - 2)
            (U.arm_add2_le α (Finset.mem_filter.mp hp2_mem).1) .inRoot := by
        unfold liftedDelta yp xp2 SlotHooks.rootDim
        congr 1
        simp only [hp2_add]
      have hlip := muHat_lipschitz yp xp2
      rw [hyp_eq] at hlip
      have habs := hdelta_abs α (p - 2) hp2_mem
      have hmu_xp2 := hmu_le α (p - 2) hp2_mem
      have hmu_yp : muHat yp ≤ 4 * (n : ℝ) ^ 2 * U.P_tr i + 3 * U.P_tr i := by
        have hle := le_trans (le_abs_self (muHat yp - muHat xp2)) (le_trans hlip habs)
        linarith
      have h1 : muHat ((bInc (U.families α) (U.π.beforeEl i) i p hp_le : ℝ) / (Cbin n p : ℝ)) ≤
          2 * muHat yp := hlow_b.2
      linarith
    -- Term 3: for low `i`, `b_{i, ℓ} / d ≤ (12 n^2 + 3) P_i^tr`
    have hterm3 :
        (if i ∈ U.lowSet α then
          (bInc (U.families α) (U.π.beforeEl i) i ℓ (U.end_le α) : ℝ) / (endDim n : ℝ)
        else 0) ≤ (12 * (n : ℝ) ^ 2 + 3) * U.P_tr i := by
      split_ifs with hlow_mem
      · have hnot_hi : ¬ (Cbin n p < 2 * vInc (U.families α) (U.π.beforeEl i) i p hp_le) :=
          (Finset.mem_filter.mp hlow_mem).2
        have h2v_le : 2 * vInc (U.families α) (U.π.beforeEl i) i p hp_le ≤ Cbin n p := by omega
        have hvl_le : vInc (U.families α) (U.π.beforeEl i) i p hp_le + 2 * slot.innerDim i p ≤
            Cbin n p := hlow_v.1
        have hx_le34 :
            liftedDensity slot (U.families α) (U.π.beforeEl i) i p hp_le .inRoot ≤ (3 : ℝ) / 4 := by
          unfold liftedDensity SlotHooks.rootDim
          have hnat : 4 * (vInc (U.families α) (U.π.beforeEl i) i p hp_le + slot.innerDim i p) ≤
              3 * Cbin n p := by omega
          have hR : 4 * ((vInc (U.families α) (U.π.beforeEl i) i p hp_le + slot.innerDim i p : ℕ) : ℝ) ≤
              3 * (Cbin n p : ℝ) := by exact_mod_cast hnat
          rw [div_le_div_iff₀ hCp_posR (by norm_num)]
          linarith
        have hx_le3mu := muHat_of_le_three_quarters (hdens_bounds α p hp_mem .inRoot).1 hx_le34
        have hmu_xp := hmu_le α p hp_mem
        have habs_p := hdelta_abs α p hp_mem
        have hp_add : p + 2 = ℓ := U.hp α
        have hd_eq : Cbin n ℓ = endDim n := by
          cases α
          · rfl
          · exact U.window.ends.2.2.2.2.symm
        have hb_le_out :
            (bInc (U.families α) (U.π.beforeEl i) i ℓ (U.end_le α) : ℝ) / (endDim n : ℝ) ≤
            liftedDensity slot (U.families α) (U.π.beforeEl i) i p hp_le .inRoot +
              liftedDelta slot (U.families α) (U.π.beforeEl i) i p
                (U.arm_add2_le α (Finset.mem_filter.mp hp_mem).1) .inRoot := by
          unfold liftedDelta SlotHooks.rootDim
          simp only [hp_add, hd_eq]
          rw [add_sub_cancel]
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) (le_of_lt hd_pos)
        have hdel_le : liftedDelta slot (U.families α) (U.π.beforeEl i) i p
            (U.arm_add2_le α (Finset.mem_filter.mp hp_mem).1) .inRoot ≤ 3 * U.P_tr i :=
          le_trans (le_abs_self _) habs_p
        linarith
      · nlinarith
    have hLam_eq : U.LambdaAt α i =
        ((min (vInc (U.families α) (U.π.beforeEl i) i p hp_le)
              (Cbin n p - vInc (U.families α) (U.π.beforeEl i) i p hp_le) : ℕ) : ℝ) / (Cbin n p : ℝ) +
        ((min (bInc (U.families α) (U.π.beforeEl i) i p hp_le)
              (Cbin n p - bInc (U.families α) (U.π.beforeEl i) i p hp_le) : ℕ) : ℝ) / (Cbin n p : ℝ) +
        (if i ∈ U.lowSet α then
          (bInc (U.families α) (U.π.beforeEl i) i ℓ (U.end_le α) : ℝ) / (endDim n : ℝ)
        else 0) := by
      unfold TRun.LambdaAt
      push_cast
      rw [add_div]
    have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    rw [hLam_eq]
    nlinarith

/-! ### Contract 18/25: `highProjectionT` (`L161` items 2, 3, 5; exact `U.π` and arm split) -/

/-- Auxiliary list filtration bound using `stepRank`: for any list `L` of indices and starting
submodule `S`, filtering `S` by `singleMap` along `L` lowers dimension by the sum of conditional
ranks along `L`. -/
theorem stepRank_list_eval {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (a : EvalFamily K n ι L n2) (j : ℕ) (hj : j ≤ n)
    (S : Submodule K (evalSpace K n a.tagged j)) (xs : List ι) :
    Module.finrank K (LinearMap.range ((evalMap a xs.toFinset j hj).domRestrict S)) =
      ∑ k ∈ (Finset.range xs.length).attach,
        Module.finrank K (LinearMap.range
          ((singleMap a (xs.get ⟨k.1, Finset.mem_range.mp k.2⟩) j hj).domRestrict
            (S ⊓ LinearMap.ker (evalMap a (xs.take k.1).toFinset j hj)))) := by
  induction xs using List.reverseRecOn with
  | nil =>
    have hbot : LinearMap.range ((evalMap a (∅ : Finset ι) j hj).domRestrict S) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨⟨x, _⟩, rfl⟩
      funext ⟨e, he⟩
      exact absurd he (Finset.notMem_empty e)
    rw [List.toFinset_nil, hbot]
    simp
  | append_singleton xs x ih =>
    have hlen : (xs ++ [x]).length = xs.length + 1 := by simp
    have hset : (xs ++ [x]).toFinset = insert x xs.toFinset := by
      ext e; simp
    have hstep1 := stepRank (evalMap a (insert x xs.toFinset) j hj) S
    have hstep2 := stepRank (evalMap a xs.toFinset j hj) S
    have hstep3 := stepRank (singleMap a x j hj) (S ⊓ LinearMap.ker (evalMap a xs.toFinset j hj))
    have hker : S ⊓ LinearMap.ker (evalMap a (insert x xs.toFinset) j hj) =
        (S ⊓ LinearMap.ker (evalMap a xs.toFinset j hj)) ⊓ LinearMap.ker (singleMap a x j hj) := by
      rw [evalMap_ker_insert, inf_assoc]
    rw [hker] at hstep1
    have hdiff :
        Module.finrank K (LinearMap.range ((evalMap a (xs ++ [x]).toFinset j hj).domRestrict S)) =
        Module.finrank K (LinearMap.range ((evalMap a xs.toFinset j hj).domRestrict S)) +
        Module.finrank K (LinearMap.range
          ((singleMap a x j hj).domRestrict (S ⊓ LinearMap.ker (evalMap a xs.toFinset j hj)))) := by
      rw [hset]; omega
    rw [hdiff, ih]
    -- Rewrite the RHS sum over `Finset.range (xs.length + 1)` via `Finset.sum_range_succ`
    have hsum_eq :
        (∑ k ∈ (Finset.range (xs ++ [x]).length).attach,
          Module.finrank K (LinearMap.range
            ((singleMap a ((xs ++ [x]).get ⟨k.1, Finset.mem_range.mp k.2⟩) j hj).domRestrict
              (S ⊓ LinearMap.ker (evalMap a ((xs ++ [x]).take k.1).toFinset j hj))))) =
        (∑ k ∈ (Finset.range xs.length).attach,
          Module.finrank K (LinearMap.range
            ((singleMap a (xs.get ⟨k.1, Finset.mem_range.mp k.2⟩) j hj).domRestrict
              (S ⊓ LinearMap.ker (evalMap a (xs.take k.1).toFinset j hj))))) +
        Module.finrank K (LinearMap.range
          ((singleMap a x j hj).domRestrict (S ⊓ LinearMap.ker (evalMap a xs.toFinset j hj)))) := by
      let g : ℕ → ℕ := fun k =>
        if hk : k < (xs ++ [x]).length then
          Module.finrank K (LinearMap.range
            ((singleMap a ((xs ++ [x]).get ⟨k, hk⟩) j hj).domRestrict
              (S ⊓ LinearMap.ker (evalMap a ((xs ++ [x]).take k).toFinset j hj))))
        else 0
      have hL :
          (∑ k ∈ (Finset.range (xs ++ [x]).length).attach,
            Module.finrank K (LinearMap.range
              ((singleMap a ((xs ++ [x]).get ⟨k.1, Finset.mem_range.mp k.2⟩) j hj).domRestrict
                (S ⊓ LinearMap.ker (evalMap a ((xs ++ [x]).take k.1).toFinset j hj))))) =
          ∑ k ∈ Finset.range (xs.length + 1), g k := by
        rw [← hlen, ← Finset.sum_attach (Finset.range (xs ++ [x]).length) g]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [g, Finset.mem_range.mp k.2, ↓reduceDIte]
      rw [hL, Finset.sum_range_succ]
      congr 1
      · rw [← Finset.sum_attach (Finset.range xs.length) g]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hk_lt : k.1 < xs.length := Finset.mem_range.mp k.2
        have hk_lt' : k.1 < (xs ++ [x]).length := by rw [hlen]; omega
        simp only [g, hk_lt', ↓reduceDIte]
        have hget : (xs ++ [x]).get ⟨k.1, hk_lt'⟩ = xs.get ⟨k.1, hk_lt⟩ := by
          simp [List.get_eq_getElem, List.getElem_append_left hk_lt]
        have htake : (xs ++ [x]).take k.1 = xs.take k.1 :=
          List.take_append_of_le_length (le_of_lt hk_lt)
        rw [hget, htake]
      · have hlast : xs.length < (xs ++ [x]).length := by rw [hlen]; omega
        simp only [g, hlast, ↓reduceDIte]
        have hget : (xs ++ [x]).get ⟨xs.length, hlast⟩ = x := by
          simp [List.get_eq_getElem]
        have htake : (xs ++ [x]).take xs.length = xs := by simp
        rw [hget, htake]
    exact hsum_eq.symm

/-- Order-preservation property for `inducedList`: elements in `take k` precede element `get k`
in the ambient `IndexOrder`. -/
theorem inducedList_take_lt {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : IndexOrder ι) (E : Finset ι) {k : ℕ} (hk : k < (e.inducedList E).length)
    {y : ι} (hy : y ∈ (e.inducedList E).take k) :
    e.enum.symm y < e.enum.symm ((e.inducedList E).get ⟨k, hk⟩) := by
  have hsorted : ((e.inducedList E).map (fun x => (e.enum.symm x).val)).Pairwise (· < ·) := by
    unfold IndexOrder.inducedList
    have hbase : ((List.finRange e.m).map e.enum).Pairwise
        (fun a b => (e.enum.symm a).val < (e.enum.symm b).val) := by
      rw [List.pairwise_map]
      have hfr : (List.finRange e.m).Pairwise (fun a b : Fin e.m => a.val < b.val) := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp [hij]
      exact hfr.imp (by intro a b hab; simpa using hab)
    have hfilt := hbase.filter (fun x => decide (x ∈ E))
    exact List.pairwise_map.mpr hfilt
  obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hy
  have hj_lt : j < k := by
    have : j < min k (e.inducedList E).length := by simpa [List.length_take] using hj_len
    omega
  have hj_lt_all : j < (e.inducedList E).length := lt_trans hj_lt hk
  have hy_eq : (e.inducedList E)[j]'hj_lt_all = y := by
    rw [← hj_eq, List.getElem_take]
  have hpair := (List.pairwise_iff_getElem.mp hsorted) j k
    (by simpa using hj_lt_all) (by simpa using hk) hj_lt
  simp only [List.getElem_map, hy_eq] at hpair
  exact hpair

/-- Elements of `E` strictly preceding `(e.inducedList E).get k` lie in `(e.inducedList E).take k`. -/
theorem mem_inducedList_take_of_lt {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : IndexOrder ι) (E : Finset ι) {k : ℕ} (hk : k < (e.inducedList E).length)
    {y : ι} (hyE : y ∈ E) (hlt : e.enum.symm y < e.enum.symm ((e.inducedList E).get ⟨k, hk⟩)) :
    y ∈ (e.inducedList E).take k := by
  have hy_mem : y ∈ e.inducedList E := (e.mem_inducedList E y).mpr hyE
  obtain ⟨j, hj_eq⟩ := List.mem_iff_get.mp hy_mem
  have hjk : j.val < k := by
    by_contra hge
    push Not at hge
    rcases Nat.eq_or_lt_of_le hge with hEq | hgt
    · have : y = (e.inducedList E).get ⟨k, hk⟩ := by
        rw [← hj_eq]; congr 1; exact Fin.ext hEq.symm
      rw [this] at hlt
      exact lt_irrefl _ hlt
    · have hmem_j : (e.inducedList E).get ⟨k, hk⟩ ∈ (e.inducedList E).take j.val := by
        rw [List.mem_iff_getElem]
        refine ⟨k, by simp [List.length_take]; omega, ?_⟩
        rw [List.getElem_take]; rfl
      have hback := inducedList_take_lt e E j.2 hmem_j
      rw [hj_eq] at hback
      exact lt_asymm hlt hback
  rw [List.mem_iff_getElem]
  refine ⟨j.val, by simp [List.length_take]; omega, ?_⟩
  rw [List.getElem_take]
  exact hj_eq

/-- Bilinear operator multiplication transported to degree `c` (`a + b = c`). -/
noncomputable def mulOpTransport {K : Type u} [Field K] {n a b c : ℕ} (h : a + b = c) :
    Op K n a →ₗ[K] Op K n b →ₗ[K] Op K n c :=
  (mulOp K n a b).compr₂ (opTransport h).toLinearMap

theorem mulOpTransport_val {K : Type u} [Field K] {n a b c : ℕ} (h : a + b = c)
    (f : Op K n a) (x : Op K n b) :
    (mulOpTransport h f x).val.1 = f.val.1 * x.val.1 := by
  change (opTransport h (mulOp K n a b f x)).val.1 = f.val.1 * x.val.1
  rw [opTransport_val, mulOp_val]

/-- Bilinear cellwise operator multiplication on `marked` evaluation spaces (`1 ≤ b, c ≤ n`). -/
noncomputable def markedMul {K : Type u} [Field K] {n a b c : ℕ}
    (hb : 1 ≤ b ∧ b ≤ n) (hc : 1 ≤ c ∧ c ≤ n) (h : a + (b - 1) = c - 1) :
    Op K n a →ₗ[K] evalSpace K n true b →ₗ[K] evalSpace K n true c where
  toFun f :=
    { toFun := fun w => (markedEquivTrue K hc).symm (fun g =>
        mulOpTransport h f ((markedEquivTrue K hb) w g))
      map_add' := fun w₁ w₂ => by
        rw [← map_add (markedEquivTrue K hc).symm]; congr 1; funext g
        simp only [map_add, Pi.add_apply]
      map_smul' := fun r w => by
        rw [← map_smul (markedEquivTrue K hc).symm]; congr 1; funext g
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
  map_add' f₁ f₂ := by
    apply LinearMap.ext; intro w
    change (markedEquivTrue K hc).symm (fun g => mulOpTransport h (f₁ + f₂) ((markedEquivTrue K hb) w g)) =
      (markedEquivTrue K hc).symm (fun g => mulOpTransport h f₁ ((markedEquivTrue K hb) w g)) +
      (markedEquivTrue K hc).symm (fun g => mulOpTransport h f₂ ((markedEquivTrue K hb) w g))
    rw [← map_add (markedEquivTrue K hc).symm]; congr 1; funext g
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]
  map_smul' r f := by
    apply LinearMap.ext; intro w
    change (markedEquivTrue K hc).symm (fun g => mulOpTransport h (r • f) ((markedEquivTrue K hb) w g)) =
      r • (markedEquivTrue K hc).symm (fun g => mulOpTransport h f ((markedEquivTrue K hb) w g))
    rw [← map_smul (markedEquivTrue K hc).symm]; congr 1; funext g
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply]

theorem marked_contact {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n3 : 3 ≤ n}
    (dLift : GridLift K n ι L) : ContactCompatible (marked K n ι L n3 dLift) := by
  intro p _ hp0 hp1
  change 1 ≤ p ∧ p ≤ n at hp0
  change 1 ≤ p + 1 ∧ p + 1 ≤ n at hp1
  refine ⟨marked_pi_surjective dLift hp0, marked_pi_surjective dLift hp1, ?_⟩
  intro f
  let μ1p := markedMul (K := K) (n := n) hp0 hp1 (show 1 + (p - 1) = p + 1 - 1 by omega)
  refine ⟨μ1p f, ?_⟩
  intro w
  let w' : evalSpace K n true p := w
  refine ⟨fun i => ?_, ?_⟩
  · apply Op.ext; apply Subtype.ext
    change ((marked K n ι L n3 dLift).e i (p + 1) (μ1p f w')).val.1 =
      (opTransport (show 1 + p = p + 1 by omega)
        (mulOp K n 1 p f ((marked K n ι L n3 dLift).e i p w'))).val.1
    rw [marked_e_true (n3 := n3) dLift hp1, marked_e_true (n3 := n3) dLift hp0,
      opTransport_val, mulOp_val, Op.val_finset_sum, Op.val_finset_sum,
      Submodule.coe_sum, Submodule.coe_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    simp only [μ1p, markedMul, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
      opTransport_val, mulOpTransport_val, mulOp_val, mul_assoc]
  · apply Op.ext; apply Subtype.ext
    change ((marked K n ι L n3 dLift).π (p + 1) (μ1p f w')).val.1 =
      (opTransport (show 1 + p = p + 1 by omega)
        (mulOp K n 1 p f ((marked K n ι L n3 dLift).π p w'))).val.1
    rw [marked_pi_true (n3 := n3) dLift hp1, marked_pi_true (n3 := n3) dLift hp0,
      opTransport_val, mulOp_val, Op.val_finset_sum, Op.val_finset_sum,
      Submodule.coe_sum, Submodule.coe_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    simp only [μ1p, markedMul, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
      opTransport_val, mulOpTransport_val, mulOp_val, mul_assoc]

theorem TRun.families_contact {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    ContactCompatible (U.families α) := by
  cases α
  · exact ordinary_contact
  · exact marked_contact (n3 := n3) dLift

/-- Build `ActPack` for either unweighted evaluation family (`ordinary` or `marked`). -/
noncomputable def buildActPack {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    ActPack K n ι L (by omega) (U.families α) (lastSrc n α) (endDeg n α) (U.hp α) (U.he α) := by
  set p := lastSrc n α
  set ℓ := endDeg n α
  have hp : p + 2 = ℓ := U.hp α
  have he : 1 ≤ ℓ ∧ ℓ < n := U.he α
  have hp5 : 5 ≤ p := (U.window.last α).2.1
  cases α with
  | ordArm =>
    refine
      { μ1_p := mulOpTransport (show 1 + p = p + 1 by omega)
        μ1_p1 := mulOpTransport (show 1 + (p + 1) = ℓ by omega)
        μ2 := (mulOpTransport (show 2 + p = ℓ by omega)).comp (J_phys K n (by omega)).subtype
        compat_p := fun f x => ⟨fun _ => rfl, rfl⟩
        compat_p1 := fun f x => ⟨fun _ => rfl, rfl⟩
        compat_2 := fun Q x => ⟨fun _ => rfl, rfl⟩
        comm := fun f g x => by
          let x' : Op K n p := x
          apply Op.ext; apply Subtype.ext
          change (mulOpTransport (show 1 + (p + 1) = ℓ by omega) f
              (mulOpTransport (show 1 + p = p + 1 by omega) g x')).val.1 =
            (mulOpTransport (show 1 + (p + 1) = ℓ by omega) g
              (mulOpTransport (show 1 + p = p + 1 by omega) f x')).val.1
          rw [mulOpTransport_val, mulOpTransport_val, mulOpTransport_val, mulOpTransport_val]
          exact mul_left_comm f.val.1 g.val.1 x'.val.1
        deg2_eq := fun Q f g hQ x => by
          let x' : Op K n p := x
          apply Op.ext; apply Subtype.ext
          change (mulOpTransport (show 2 + p = ℓ by omega) Q.1 x').val.1 =
            (mulOpTransport (show 1 + (p + 1) = ℓ by omega) f
              (mulOpTransport (show 1 + p = p + 1 by omega) g x')).val.1
          rw [mulOpTransport_val, mulOpTransport_val, mulOpTransport_val]
          have hQv : Q.1.val.1 = f.val.1 * g.val.1 := by
            have := congrArg (fun a : Op K n 2 => a.val.1) hQ
            rw [opTransport_val, mulOp_val] at this
            exact this
          rw [hQv, mul_assoc]
        deg2_lin := fun Q c hQ x => by
          let x' : Op K n p := x
          apply Op.ext; apply Subtype.ext
          change (mulOpTransport (show 2 + p = ℓ by omega) Q.1 x').val.1 =
            (∑ gc : Cell n × Cell n, c gc •
              mulOpTransport (show 1 + (p + 1) = ℓ by omega) (opX K n gc.1)
                (mulOpTransport (show 1 + p = p + 1 by omega) (opX K n gc.2) x')).val.1
          rw [mulOpTransport_val, Op.val_finset_sum, Submodule.coe_sum]
          have hQv : Q.1.val.1 = ∑ gc : Cell n × Cell n,
              c gc • ((opX K n gc.1).val.1 * (opX K n gc.2).val.1) := by
            have := congrArg (fun a : Op K n 2 => a.val.1) hQ
            rw [Op.val_finset_sum, Submodule.coe_sum] at this
            rw [this]
            refine Finset.sum_congr rfl (fun gc _ => ?_)
            change c gc • (opTransport (show 1 + 1 = 2 by omega) (mulOp K n 1 1 (opX K n gc.1) (opX K n gc.2))).val.1 = _
            rw [opTransport_val, mulOp_val]
          rw [hQv, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun gc _ => ?_)
          change c gc • ((opX K n gc.1).val.1 * (opX K n gc.2).val.1) * x'.val.1 =
            c gc • (mulOpTransport _ (opX K n gc.1) (mulOpTransport _ (opX K n gc.2) x')).val.1
          rw [mulOpTransport_val, mulOpTransport_val, smul_mul_assoc, mul_assoc] }
  | tagArm =>
    have hp0 : 1 ≤ p ∧ p ≤ n := ⟨by omega, by omega⟩
    have hp1 : 1 ≤ p + 1 ∧ p + 1 ≤ n := ⟨by omega, by omega⟩
    have hℓ0 : 1 ≤ ℓ ∧ ℓ ≤ n := ⟨he.1, le_of_lt he.2⟩
    let μ1p := markedMul (K := K) (n := n) hp0 hp1 (show 1 + (p - 1) = p + 1 - 1 by omega)
    let μ1p1 := markedMul (K := K) (n := n) hp1 hℓ0 (show 1 + (p + 1 - 1) = ℓ - 1 by omega)
    let μ2m := (markedMul (K := K) (n := n) hp0 hℓ0 (show 2 + (p - 1) = ℓ - 1 by omega)).comp
      (J_phys K n (by omega)).subtype
    refine
      { μ1_p := μ1p
        μ1_p1 := μ1p1
        μ2 := μ2m
        compat_p := fun f w => by
          let w' : evalSpace K n true p := w
          refine ⟨fun i => ?_, ?_⟩
          · apply Op.ext; apply Subtype.ext
            change ((marked K n ι L n3 dLift).e i (p + 1) (μ1p f w')).val.1 =
              (opTransport (show 1 + p = p + 1 by omega)
                (mulOp K n 1 p f ((marked K n ι L n3 dLift).e i p w'))).val.1
            rw [marked_e_true (n3 := n3) dLift hp1, marked_e_true (n3 := n3) dLift hp0,
              opTransport_val, mulOp_val, Op.val_finset_sum, Op.val_finset_sum,
              Submodule.coe_sum, Submodule.coe_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun g _ => ?_)
            simp only [μ1p, markedMul, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
              opTransport_val, mulOpTransport_val, mulOp_val, mul_assoc]
          · apply Op.ext; apply Subtype.ext
            change ((marked K n ι L n3 dLift).π (p + 1) (μ1p f w')).val.1 =
              (opTransport (show 1 + p = p + 1 by omega)
                (mulOp K n 1 p f ((marked K n ι L n3 dLift).π p w'))).val.1
            rw [marked_pi_true (n3 := n3) dLift hp1, marked_pi_true (n3 := n3) dLift hp0,
              opTransport_val, mulOp_val, Op.val_finset_sum, Op.val_finset_sum,
              Submodule.coe_sum, Submodule.coe_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun g _ => ?_)
            simp only [μ1p, markedMul, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
              opTransport_val, mulOpTransport_val, mulOp_val, mul_assoc]
        compat_p1 := fun f w => by
          let w' : evalSpace K n true (p + 1) := w
          refine ⟨fun i => ?_, ?_⟩
          · apply Op.ext; apply Subtype.ext
            change ((marked K n ι L n3 dLift).e i ℓ (μ1p1 f w')).val.1 =
              (opTransport (show 1 + (p + 1) = ℓ by omega)
                (mulOp K n 1 (p + 1) f ((marked K n ι L n3 dLift).e i (p + 1) w'))).val.1
            rw [marked_e_true (n3 := n3) dLift hℓ0, marked_e_true (n3 := n3) dLift hp1,
              opTransport_val, mulOp_val, Op.val_finset_sum, Op.val_finset_sum,
              Submodule.coe_sum, Submodule.coe_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun g _ => ?_)
            simp only [μ1p1, markedMul, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
              opTransport_val, mulOpTransport_val, mulOp_val, mul_assoc]
          · apply Op.ext; apply Subtype.ext
            change ((marked K n ι L n3 dLift).π ℓ (μ1p1 f w')).val.1 =
              (opTransport (show 1 + (p + 1) = ℓ by omega)
                (mulOp K n 1 (p + 1) f ((marked K n ι L n3 dLift).π (p + 1) w'))).val.1
            rw [marked_pi_true (n3 := n3) dLift hℓ0, marked_pi_true (n3 := n3) dLift hp1,
              opTransport_val, mulOp_val, Op.val_finset_sum, Op.val_finset_sum,
              Submodule.coe_sum, Submodule.coe_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun g _ => ?_)
            simp only [μ1p1, markedMul, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
              opTransport_val, mulOpTransport_val, mulOp_val, mul_assoc]
        compat_2 := fun Q w => by
          let w' : evalSpace K n true p := w
          refine ⟨fun i => ?_, ?_⟩
          · apply Op.ext; apply Subtype.ext
            change ((marked K n ι L n3 dLift).e i ℓ (μ2m Q w')).val.1 =
              (opTransport (show 2 + p = ℓ by omega)
                (mulOp K n 2 p Q.1 ((marked K n ι L n3 dLift).e i p w'))).val.1
            rw [marked_e_true (n3 := n3) dLift hℓ0, marked_e_true (n3 := n3) dLift hp0,
              opTransport_val, mulOp_val, Op.val_finset_sum, Op.val_finset_sum,
              Submodule.coe_sum, Submodule.coe_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun g _ => ?_)
            simp only [μ2m, markedMul, LinearMap.comp_apply, Submodule.coe_subtype,
              LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
              opTransport_val, mulOpTransport_val, mulOp_val, mul_assoc]
          · apply Op.ext; apply Subtype.ext
            change ((marked K n ι L n3 dLift).π ℓ (μ2m Q w')).val.1 =
              (opTransport (show 2 + p = ℓ by omega)
                (mulOp K n 2 p Q.1 ((marked K n ι L n3 dLift).π p w'))).val.1
            rw [marked_pi_true (n3 := n3) dLift hℓ0, marked_pi_true (n3 := n3) dLift hp0,
              opTransport_val, mulOp_val, Op.val_finset_sum, Op.val_finset_sum,
              Submodule.coe_sum, Submodule.coe_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun g _ => ?_)
            simp only [μ2m, markedMul, LinearMap.comp_apply, Submodule.coe_subtype,
              LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
              opTransport_val, mulOpTransport_val, mulOp_val, mul_assoc]
        comm := fun f g w => by
          let w' : evalSpace K n true p := w
          apply (markedEquivTrue K hℓ0).injective
          funext c
          apply Op.ext; apply Subtype.ext
          change (markedEquivTrue K hℓ0 (μ1p1 f (μ1p g w')) c).val.1 =
            (markedEquivTrue K hℓ0 (μ1p1 g (μ1p f w')) c).val.1
          simp only [μ1p, μ1p1, markedMul, LinearMap.coe_mk, AddHom.coe_mk,
            LinearEquiv.apply_symm_apply, mulOpTransport_val]
          exact mul_left_comm f.val.1 g.val.1 ((markedEquivTrue K hp0 w' c).val.1)
        deg2_eq := fun Q f g hQ w => by
          let w' : evalSpace K n true p := w
          apply (markedEquivTrue K hℓ0).injective
          funext c
          apply Op.ext; apply Subtype.ext
          change (markedEquivTrue K hℓ0 (μ2m Q w') c).val.1 =
            (markedEquivTrue K hℓ0 (μ1p1 f (μ1p g w')) c).val.1
          simp only [μ1p, μ1p1, μ2m, markedMul, LinearMap.comp_apply, Submodule.coe_subtype,
            LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, mulOpTransport_val]
          have hQv : Q.1.val.1 = f.val.1 * g.val.1 := by
            have := congrArg (fun a : Op K n 2 => a.val.1) hQ
            rw [opTransport_val, mulOp_val] at this
            exact this
          rw [hQv, mul_assoc]
        deg2_lin := fun Q c hQ w => by
          let w' : evalSpace K n true p := w
          apply (markedEquivTrue K hℓ0).injective
          change (markedEquivTrue K hℓ0 (μ2m Q w')) =
            markedEquivTrue K hℓ0 (∑ gc : Cell n × Cell n,
              c gc • μ1p1 (opX K n gc.1) (μ1p (opX K n gc.2) w'))
          rw [map_sum]
          funext cell
          apply Op.ext; apply Subtype.ext
          rw [Finset.sum_apply, Op.val_finset_sum, Submodule.coe_sum]
          simp only [μ2m, markedMul, LinearMap.comp_apply, Submodule.coe_subtype,
            LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, mulOpTransport_val]
          have hQv : Q.1.val.1 = ∑ gc : Cell n × Cell n,
              c gc • ((opX K n gc.1).val.1 * (opX K n gc.2).val.1) := by
            have := congrArg (fun a : Op K n 2 => a.val.1) hQ
            rw [Op.val_finset_sum, Submodule.coe_sum] at this
            rw [this]
            refine Finset.sum_congr rfl (fun gc _ => ?_)
            change c gc • (opTransport (show 1 + 1 = 2 by omega) (mulOp K n 1 1 (opX K n gc.1) (opX K n gc.2))).val.1 = _
            rw [opTransport_val, mulOp_val]
          rw [hQv, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun gc _ => ?_)
          rw [map_smul, Pi.smul_apply]
          change c gc • ((opX K n gc.1).val.1 * (opX K n gc.2).val.1) *
              ((markedEquivTrue K hp0 w' cell).val.1) =
            c gc • ((markedEquivTrue K hℓ0 (μ1p1 (opX K n gc.1) (μ1p (opX K n gc.2) w')) cell).val.1)
          simp only [μ1p, μ1p1, markedMul, LinearMap.coe_mk, AddHom.coe_mk,
            LinearEquiv.apply_symm_apply, mulOpTransport_val, smul_mul_assoc, mul_assoc] }

/-- Build linear tuple recovery map `R` at any degree `j < n` (and `1 ≤ j` for `tagArm`)
directly from `recoverOrd21` and `recoverTag21`. -/
theorem buildRecovery {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n}
    {plan : UpstreamNumericPlan} {n3 : 3 ≤ n}
    {slot : SlotHooks K n ι L (by omega)} {dLift : GridLift K n ι L}
    (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) (j : ℕ) (hj_lt : j < n)
    (hj_pos : α = .tagArm → 1 ≤ j) :
    ∃ R : TupleSpace K n ι (n - j) →ₗ[K] Hom K n (n - j),
      ∀ x, R (fullTupleMap (U.families α) j (le_of_lt hj_lt) x) =
        targetMap (U.families α) j (le_of_lt hj_lt) x := by
  cases α with
  | ordArm =>
    have h1nj : 1 ≤ n - j := by omega
    have hhom_mem : ∀ tup : TupleSpace K n ι (n - j),
        (((n - j : ℕ) : K)⁻¹ •
          ∑ g : Cell n, MvPolynomial.X g *
            ∑ i : ι, act K n (dLift.d i g).val.1 (tup i).1) ∈
        MvPolynomial.homogeneousSubmodule (Cell n) K (n - j) := by
      intro tup
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun g _ => ?_))
      have hsum_mem : (∑ i : ι, act K n (dLift.d i g).val.1 (tup i).1) ∈
          MvPolynomial.homogeneousSubmodule (Cell n) K (n - j - 1) := by
        refine Submodule.sum_mem _ (fun i _ => ?_)
        exact (diff K n 1 (n - j) h1nj (dLift.d i g) (tup i)).2
      have hmul := MvPolynomial.IsHomogeneous.mul
        ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X g)).mp (opX K n g).val.2)
        ((MvPolynomial.mem_homogeneousSubmodule (n - j - 1) _).mp hsum_mem)
      rw [show 1 + (n - j - 1) = n - j by omega] at hmul
      exact (MvPolynomial.mem_homogeneousSubmodule (n - j) _).mpr hmul
    let R : TupleSpace K n ι (n - j) →ₗ[K] Hom K n (n - j) :=
      { toFun := fun tup => ⟨_, hhom_mem tup⟩
        map_add' := fun t₁ t₂ => Subtype.ext (by
          simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib, mul_add,
            smul_add])
        map_smul' := fun c t => Subtype.ext (by
          simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul, ← Finset.smul_sum,
            mul_smul_comm, RingHom.id_apply]
          rw [smul_comm]) }
    refine ⟨R, fun f => Subtype.ext ?_⟩
    exact (recoverOrd21 K n ι L n3 dLift j hj_lt f).1.symm
  | tagArm =>
    have h1j : 1 ≤ j ∧ j ≤ n := ⟨hj_pos rfl, le_of_lt hj_lt⟩
    let R : TupleSpace K n ι (n - j) →ₗ[K] Hom K n (n - j) :=
      { toFun := fun tup => ∑ i : ι, tup i
        map_add' := fun t₁ t₂ => by simp [Finset.sum_add_distrib]
        map_smul' := fun c t => by simp [Finset.smul_sum] }
    refine ⟨R, fun u => Subtype.ext ?_⟩
    change (∑ i : ι, singleMap (U.families .tagArm) i j (le_of_lt hj_lt) u).1 = _
    rw [Submodule.coe_sum]
    exact (recoverTag21 K n ι L n3 dLift j h1j u).2.1

theorem ker_readEval_cast {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    (slot : SlotHooks K n ι L n2) (a : EvalFamily K n ι L n2) (E : Finset ι)
    {j₁ j₂ : ℕ} (h : j₁ = j₂) (hj₁ : j₁ ≤ n) (hj₂ : j₂ ≤ n)
    (x : evalSpace K n a.tagged j₂)
    (hx : slot.readEval a E j₁ hj₁ (evalSpaceCast h.symm x) = 0) :
    x ∈ LinearMap.ker (evalMap a E j₂ hj₂) := by
  subst h
  have hker : x ∈ LinearMap.ker (slot.readEval a E j₁ hj₂) := hx
  rwa [slot.ker_evalMap_eq_ker_readEval]

/-- Contract 18/25: `highProjectionT`. Constructs `B : HighData` tied strictly to `U.π` and the
exact arm partition (`L161` items 2, 3, 5) and proves all three ordered projection rank bounds. -/
theorem highProjectionT (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n)
    (plan : UpstreamNumericPlan) (n3 : 3 ≤ n)
    (slot : SlotHooks K n ι L (by omega)) (dLift : GridLift K n ι L)
    (U : TRun K n ι L plan n3 slot dLift) (α : ArmT) :
    ∃ B : HighData K n ι L (by omega) slot (lastSrc n α) (endDeg n α) (U.hp α) (U.he α)
        (U.families α),
      B.order = U.π ∧
      B.split.D1 = U.D1 ∧
      B.split.H = U.H ∧
      B.split.high = U.highSet α ∧
      B.split.low = U.lowSet α ∧
      (∑ i ∈ U.highSet α,
        vInc (U.families α) (U.π.beforeEl i) i (lastSrc n α) (U.last_le α)) ≤
        Module.finrank K (LinearMap.range
          (highEval slot (U.families α) B.split.D1 B.split.high (lastSrc n α) (U.last_le α))) ∧
      Module.finrank K (LinearMap.ker B.π) ≤ U.thetaArm α ∧
      Module.finrank K
          (highErr slot (U.families α) B.split.D1 B.split.high
            (lastSrc n α) (endDeg n α) (U.hp α) (U.he α) B.π) ≤
        Jstar K n (by omega) * U.thetaArm α +
          (∑ i ∈ U.lowSet α,
            bInc (U.families α) (U.π.beforeEl i) i (endDeg n α) (U.end_le α)) +
          U.qArm α := by
  set p := lastSrc n α
  set ℓ := endDeg n α
  set a := U.families α
  have hp : p + 2 = ℓ := U.hp α
  have he : 1 ≤ ℓ ∧ ℓ < n := U.he α
  have hp_le : p ≤ n := U.last_le α
  have hℓ_le : ℓ ≤ n := U.end_le α
  have hp5 : 5 ≤ p := (U.window.last α).2.1
  -- Build exact `ActualPartition` tied to `U.π`
  let split : ActualPartition K n ι L (by omega) a U.π p hp_le :=
    { D1 := U.D1
      H := U.H
      disj := by
        unfold TRun.D1
        rw [Finset.disjoint_union_left]
        exact ⟨U.disj_XH, U.disj_DH⟩
      order_D1_H := fun x hx y hy => by
        apply U.order_block
        rw [U.blockIdx_of_mem_H hy]
        rcases Finset.mem_union.mp hx with hX | hD
        · rw [U.blockIdx_of_mem_X hX]; omega
        · rw [U.blockIdx_of_mem_D hD]; omega
      order_A1_rest := fun x hx y hy => by
        apply U.order_block
        have hy_sv : y ∈ U.S0 ∨ y ∈ U.V := by
          rcases U.mem_five_cases y with h | h | h | h | h
          · exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _ h)) hy
          · exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _ h)) hy
          · exact absurd (Finset.mem_union_right _ h) hy
          · exact Or.inl h
          · exact Or.inr h
        have hy_ge3 : 3 ≤ blockIdx U.X U.D U.H U.S0 y := by
          rcases hy_sv with hS | hV
          · rw [U.blockIdx_of_mem_S0 hS]
          · rw [U.blockIdx_of_mem_V hV]; omega
        have hx_le2 : blockIdx U.X U.D U.H U.S0 x ≤ 2 := by
          rcases Finset.mem_union.mp hx with hD1 | hH
          · rcases Finset.mem_union.mp hD1 with hX | hD
            · rw [U.blockIdx_of_mem_X hX]; omega
            · rw [U.blockIdx_of_mem_D hD]; omega
          · rw [U.blockIdx_of_mem_H hH]
        omega
      high := U.highSet α
      low := U.lowSet α
      split_union := by
        ext i
        simp only [TRun.highSet, TRun.lowSet, Finset.mem_union, Finset.mem_filter]
        tauto
      split_disj := by
        unfold TRun.highSet TRun.lowSet
        exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      high_def := fun i hi => by
        unfold TRun.highSet
        simp [hi]
        rfl }
  -- Construct `π` and `Hlift` via complementary projection and right inverse
  let ν := highNu slot split.high p
  let E := highEval slot a split.D1 split.high p hp_le
  let W : Submodule K (highSlotSpace slot split.high p) := Submodule.comap ν (LinearMap.range E)
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
  let π : Module.End K (highSlotSpace slot split.high p) :=
    W.subtype.comp (Submodule.projectionOnto W C hWC)
  have hidem : π.comp π = π := by
    apply LinearMap.ext; intro u
    change (Submodule.projectionOnto W C hWC
      ((Submodule.projectionOnto W C hWC u).1)).1 = (Submodule.projectionOnto W C hWC u).1
    rw [Submodule.projectionOnto_apply_left hWC]
  have hproj : LinearMap.range π = W := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      exact (Submodule.projectionOnto W C hWC u).2
    · intro w hw
      refine ⟨w, ?_⟩
      change (Submodule.projectionOnto W C hWC (⟨w, hw⟩ : W).1).1 = w
      rw [Submodule.projectionOnto_apply_left hWC]
  obtain ⟨secE, hsecE⟩ :=
    LinearMap.exists_rightInverse_of_surjective E.rangeRestrict
      (LinearMap.range_eq_top.mpr (fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩))
  let νπ : highSlotSpace slot split.high p →ₗ[K] LinearMap.range E :=
    { toFun := fun u => ⟨ν (π u), (Submodule.projectionOnto W C hWC u).2⟩
      map_add' := fun u₁ u₂ => Subtype.ext (by
        change ν (π (u₁ + u₂)) = ν (π u₁) + ν (π u₂)
        rw [map_add, map_add])
      map_smul' := fun c u => Subtype.ext (by
        change ν (π (c • u)) = c • ν (π u)
        rw [map_smul, map_smul]) }
  let Hlift : highSlotSpace slot split.high p →ₗ[K] highPre a split.D1 p hp_le := secE.comp νπ
  have hsec : E.comp Hlift = ν.comp π := by
    apply LinearMap.ext; intro u
    have h1 := congrArg (fun f => (f (νπ u)).1) hsecE
    exact h1
  -- Validity at `p`, `p + 1`, `ℓ`
  have hvalid_p1 : a.valid (p + 1) ∧ Function.Surjective (a.π (p + 1)) := by
    cases α with
    | ordArm => exact ⟨by change p + 1 ≤ n; omega, ordinary_pi_surjective _⟩
    | tagArm =>
      have h1 : 1 ≤ p + 1 ∧ p + 1 ≤ n := ⟨by omega, by omega⟩
      exact ⟨h1, marked_pi_surjective (n3 := n3) dLift h1⟩
  let B : HighData K n ι L (by omega) slot p ℓ hp he a :=
    { order := U.π
      split := split
      valid_p := ⟨U.last_valid α, U.last_surjective α⟩
      valid_p1 := hvalid_p1
      valid_ell := ⟨U.end_valid α, U.end_surjective α⟩
      π := π
      Hlift := Hlift
      idem := hidem
      proj := hproj
      sec := hsec
      actPack := buildActPack U α
      rec_p := buildRecovery U α p (by omega) (fun _ => by omega)
      rec_p1 := buildRecovery U α (p + 1) (by omega) (fun _ => by omega) }
  -- Bound 1: `rk E ≥ ∑_{i ∈ high} v_{i, p}`
  have hbound1 :
      (∑ i ∈ U.highSet α, vInc a (U.π.beforeEl i) i p hp_le) ≤
        Module.finrank K (LinearMap.range E) := by
    let xs := U.π.inducedList (U.highSet α)
    have hxs_set : xs.toFinset = U.highSet α := U.π.inducedList_toFinset (U.highSet α)
    have hxs_nd : xs.Nodup := U.π.inducedList_nodup (U.highSet α)
    have hE_eq : Module.finrank K (LinearMap.range E) =
        Module.finrank K (LinearMap.range ((evalMap a xs.toFinset p hp_le).domRestrict
          (highPre a U.D1 p hp_le))) := by
      have hker : LinearMap.ker E =
          LinearMap.ker ((evalMap a xs.toFinset p hp_le).domRestrict (highPre a U.D1 p hp_le)) := by
        ext ⟨x, hx⟩
        change x ∈ LinearMap.ker (slot.readEval a (U.highSet α) p hp_le) ↔
          x ∈ LinearMap.ker (evalMap a xs.toFinset p hp_le)
        rw [hxs_set, slot.ker_evalMap_eq_ker_readEval]
      have h1 := LinearMap.finrank_range_add_finrank_ker E
      have h2 := LinearMap.finrank_range_add_finrank_ker
        ((evalMap a xs.toFinset p hp_le).domRestrict (highPre a U.D1 p hp_le))
      have h1' : Module.finrank K (LinearMap.range E) +
          Module.finrank K (LinearMap.ker ((evalMap a xs.toFinset p hp_le).domRestrict (highPre a U.D1 p hp_le))) =
          Module.finrank K (highPre a U.D1 p hp_le) := by
        rw [← hker]
        exact h1
      omega
    rw [hE_eq, stepRank_list_eval a p hp_le (highPre a U.D1 p hp_le) xs]
    -- Compare each step against `vInc a (U.π.beforeEl (xs.get k))`
    have hsum_xs :
        (∑ i ∈ U.highSet α, vInc a (U.π.beforeEl i) i p hp_le) =
        ∑ k ∈ (Finset.range xs.length).attach,
          vInc a (U.π.beforeEl (xs.get ⟨k.1, Finset.mem_range.mp k.2⟩))
            (xs.get ⟨k.1, Finset.mem_range.mp k.2⟩) p hp_le := by
      rw [← hxs_set]
      let eFin : Fin xs.length ≃ ↥xs.toFinset :=
        Equiv.ofBijective
          (fun k => ⟨xs.get k, List.mem_toFinset.mpr (List.get_mem xs k)⟩)
          ⟨fun a b h => (List.nodup_iff_injective_get.mp hxs_nd) (congrArg Subtype.val h),
           fun ⟨y, hy⟩ => by
             obtain ⟨k, hk⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hy)
             exact ⟨k, Subtype.ext hk⟩⟩
      rw [← Finset.sum_coe_sort xs.toFinset (fun i => vInc a (U.π.beforeEl i) i p hp_le)]
      rw [← Equiv.sum_comp eFin]
      have h2 :
          (∑ k : Fin xs.length, vInc a (U.π.beforeEl (xs.get k)) (xs.get k) p hp_le) =
          ∑ k ∈ (Finset.range xs.length).attach,
            vInc a (U.π.beforeEl (xs.get ⟨k.1, Finset.mem_range.mp k.2⟩))
              (xs.get ⟨k.1, Finset.mem_range.mp k.2⟩) p hp_le := by
        let eR : Fin xs.length ≃ ↥(Finset.range xs.length) :=
          { toFun := fun k => ⟨k.1, Finset.mem_range.mpr k.2⟩
            invFun := fun k => ⟨k.1, Finset.mem_range.mp k.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Equiv.sum_comp eR
          (fun k : ↥(Finset.range xs.length) =>
            vInc a (U.π.beforeEl (xs.get ⟨k.1, Finset.mem_range.mp k.2⟩))
              (xs.get ⟨k.1, Finset.mem_range.mp k.2⟩) p hp_le)
      exact h2
    rw [hsum_xs]
    refine Finset.sum_le_sum (fun k _ => ?_)
    set i := xs.get ⟨k.1, Finset.mem_range.mp k.2⟩
    have hi_high : i ∈ U.highSet α := by
      rw [← hxs_set]; exact List.mem_toFinset.mpr (List.get_mem xs _)
    have hi_H : i ∈ U.H := (Finset.mem_filter.mp hi_high).1
    have hsub_pre : U.D1 ∪ (xs.take k.1).toFinset ⊆ U.π.beforeEl i := by
      intro y hy
      rw [IndexOrder.mem_beforeEl_iff]
      rcases Finset.mem_union.mp hy with hyD1 | hyTake
      · exact split.order_D1_H y hyD1 i hi_H
      · exact inducedList_take_lt U.π (U.highSet α) (Finset.mem_range.mp k.2)
          (List.mem_toFinset.mp hyTake)
    have hker_sub :
        LinearMap.ker (evalMap a (U.π.beforeEl i) p hp_le) ≤
        highPre a U.D1 p hp_le ⊓ LinearMap.ker (evalMap a (xs.take k.1).toFinset p hp_le) := by
      intro x hx
      refine ⟨?_, ?_⟩
      · funext ⟨y, hy⟩
        exact congrFun hx ⟨y, hsub_pre (Finset.mem_union_left _ hy)⟩
      · funext ⟨y, hy⟩
        exact congrFun hx ⟨y, hsub_pre (Finset.mem_union_right _ hy)⟩
    have hrange_le :
        LinearMap.range ((singleMap a i p hp_le).domRestrict
          (LinearMap.ker (evalMap a (U.π.beforeEl i) p hp_le))) ≤
        LinearMap.range ((singleMap a i p hp_le).domRestrict
          (highPre a U.D1 p hp_le ⊓ LinearMap.ker (evalMap a (xs.take k.1).toFinset p hp_le))) := by
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      exact ⟨⟨x, hker_sub hx⟩, rfl⟩
    exact Submodule.finrank_mono hrange_le
  -- Bound 2: `dim (ker B.π) ≤ θ_α`
  have hbound2 : Module.finrank K (LinearMap.ker B.π) ≤ U.thetaArm α := by
    have hker_eq : Module.finrank K (LinearMap.ker B.π) + Module.finrank K (LinearMap.range E) =
        Module.finrank K (highQuotSpace slot split.high p) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker B.π
      rw [hproj] at h1
      dsimp only [B] at h1
      have hν_sur : Function.Surjective ν := highNu_surjective slot split.high p
      have h2 := LinearMap.finrank_range_add_finrank_ker ν
      rw [LinearMap.range_eq_top.mpr hν_sur, finrank_top] at h2
      have h3 := LinearMap.finrank_range_add_finrank_ker (ν.domRestrict W)
      have hrgW : LinearMap.range (ν.domRestrict W) = LinearMap.range E := by
        apply le_antisymm
        · rintro _ ⟨⟨u, hu⟩, rfl⟩; exact hu
        · intro y hy
          obtain ⟨u, hu⟩ := hν_sur y
          exact ⟨⟨u, by change ν u ∈ LinearMap.range E; rw [hu]; exact hy⟩, hu⟩
      have hkerW : Module.finrank K (LinearMap.ker (ν.domRestrict W)) =
          Module.finrank K (LinearMap.ker ν) := by
        let eK : LinearMap.ker (ν.domRestrict W) ≃ₗ[K] LinearMap.ker ν :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, by change ν x.1 ∈ LinearMap.range E; rw [x.2]; exact Submodule.zero_mem _⟩, x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact LinearEquiv.finrank_eq eK
      rw [hrgW, hkerW] at h3
      change Module.finrank K (LinearMap.ker π) + Module.finrank K (LinearMap.range E) = _
      omega
    have hQ_le : Module.finrank K (highQuotSpace slot split.high p) ≤
        ∑ i ∈ U.highSet α, Cbin n p := by
      rw [Module.finrank_pi_fintype,
        Finset.sum_coe_sort (U.highSet α) (fun i => Module.finrank K (slot.Qi i p))]
      exact Finset.sum_le_sum (fun i _ => slot.Htrue_le_Cbin i p hp_le)
    have hdiff_le : Module.finrank K (LinearMap.ker B.π) ≤
        ∑ i ∈ U.highSet α, (Cbin n p - vInc a (U.π.beforeEl i) i p hp_le) := by
      have hsum_add :
          (∑ i ∈ U.highSet α, (Cbin n p - vInc a (U.π.beforeEl i) i p hp_le)) +
          (∑ i ∈ U.highSet α, vInc a (U.π.beforeEl i) i p hp_le) =
          ∑ i ∈ U.highSet α, Cbin n p := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact Nat.sub_add_cancel (slot.vInc_le_Cbin a (U.π.beforeEl i) i p hp_le)
      omega
    refine le_trans hdiff_le ?_
    have hhigh_min :
        (∑ i ∈ U.highSet α, (Cbin n p - vInc a (U.π.beforeEl i) i p hp_le)) =
        ∑ i ∈ U.highSet α,
          min (vInc a (U.π.beforeEl i) i p hp_le) (Cbin n p - vInc a (U.π.beforeEl i) i p hp_le) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hgt : Cbin n p < 2 * vInc a (U.π.beforeEl i) i p hp_le := (Finset.mem_filter.mp hi).2
      rw [min_eq_right (by omega)]
    rw [hhigh_min]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ U.H)
  -- Bound 3: `dim (highErr ...) ≤ J_* * θ_α + ∑_{low} b_{i, ℓ} + q_α`
  have hbound3 :
      Module.finrank K (highErr slot a B.split.D1 B.split.high p ℓ hp he B.π) ≤
        Jstar K n (by omega) * U.thetaArm α +
          (∑ i ∈ U.lowSet α, bInc a (U.π.beforeEl i) i ℓ hℓ_le) +
          U.qArm α := by
    let Serr : Submodule K (evalSpace K n a.tagged ℓ) :=
      LinearMap.ker (evalMap a U.D1 ℓ hℓ_le) ⊓
      LinearMap.ker (targetMap a ℓ hℓ_le) ⊓
      Submodule.comap
        ((slot.readEval a (U.highSet α) (p + 2) (by omega)).comp (evalSpaceCast hp.symm).toLinearMap)
        (highQuadImage slot (U.highSet α) p B.π)
    have herr_eq : Module.finrank K (highErr slot a B.split.D1 B.split.high p ℓ hp he B.π) =
        Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict Serr)) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ((fullTupleMap a ℓ hℓ_le).domRestrict Serr)
      have h2 := LinearMap.finrank_range_add_finrank_ker ((evalMap a Finset.univ ℓ hℓ_le).domRestrict Serr)
      have hker : LinearMap.ker ((fullTupleMap a ℓ hℓ_le).domRestrict Serr) =
          LinearMap.ker ((evalMap a Finset.univ ℓ hℓ_le).domRestrict Serr) := by
        ext ⟨x, hx⟩
        simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, funext_iff, Pi.zero_apply]
        exact ⟨fun h ⟨i, _⟩ => h i, fun h i => h ⟨i, Finset.mem_univ i⟩⟩
      have hmap : Submodule.map (fullTupleMap a ℓ hℓ_le) Serr =
          LinearMap.range ((fullTupleMap a ℓ hℓ_le).domRestrict Serr) := by
        ext y; simp [Submodule.mem_map]
      change Module.finrank K (Submodule.map (fullTupleMap a ℓ hℓ_le) Serr) = _
      rw [hmap]
      rw [hker] at h1
      omega
    rw [herr_eq]
    -- Step 3a: Quotient out `high` via `highQuadImage_finrank_le`
    let T_hi : evalSpace K n a.tagged ℓ →ₗ[K] highQuotSpace slot (U.highSet α) (p + 2) :=
      (slot.readEval a (U.highSet α) (p + 2) (by omega)).comp (evalSpaceCast hp.symm).toLinearMap
    let S1 : Submodule K (evalSpace K n a.tagged ℓ) := Serr ⊓ LinearMap.ker T_hi
    have hstep_hi :
        Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict Serr)) ≤
        Module.finrank K (LinearMap.range (T_hi.domRestrict Serr)) +
        Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict S1)) := by
      have h1 := stepRank T_hi Serr
      have h2 := stepRank (evalMap a Finset.univ ℓ hℓ_le) Serr
      have h3 := stepRank (evalMap a Finset.univ ℓ hℓ_le) S1
      have hinf_le : S1 ⊓ LinearMap.ker (evalMap a Finset.univ ℓ hℓ_le) ≤
          Serr ⊓ LinearMap.ker (evalMap a Finset.univ ℓ hℓ_le) :=
        inf_le_inf_right _ inf_le_left
      have hfin := Submodule.finrank_mono hinf_le
      change Module.finrank K Serr = Module.finrank K (LinearMap.range (T_hi.domRestrict Serr)) +
        Module.finrank K S1 at h1
      omega
    have hThi_le : Module.finrank K (LinearMap.range (T_hi.domRestrict Serr)) ≤
        Jstar K n (by omega) * U.thetaArm α := by
      have hsub : LinearMap.range (T_hi.domRestrict Serr) ≤ highQuadImage slot (U.highSet α) p B.π := by
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        exact hx.2
      calc Module.finrank K (LinearMap.range (T_hi.domRestrict Serr))
          ≤ Module.finrank K (highQuadImage slot (U.highSet α) p B.π) := Submodule.finrank_mono hsub
        _ ≤ Jstar K n (by omega) * Module.finrank K (LinearMap.ker B.π) :=
            highQuadImage_finrank_le slot (U.highSet α) p B.π
        _ ≤ Jstar K n (by omega) * U.thetaArm α := Nat.mul_le_mul_left _ hbound2
    have hS1_sub : S1 ≤ LinearMap.ker (evalMap a (U.D1 ∪ U.highSet α) ℓ hℓ_le) ⊓
        LinearMap.ker (targetMap a ℓ hℓ_le) := by
      intro x hx
      refine ⟨?_, hx.1.1.2⟩
      funext ⟨e, he⟩
      rcases Finset.mem_union.mp he with heD1 | heH
      · exact congrFun hx.1.1.1 ⟨e, heD1⟩
      · have hker_T : x ∈ LinearMap.ker T_hi := hx.2
        have hker_eval : x ∈ LinearMap.ker (evalMap a (U.highSet α) ℓ hℓ_le) :=
          ker_readEval_cast slot a (U.highSet α) hp (by omega) hℓ_le x hker_T
        exact congrFun hker_eval ⟨e, heH⟩
    -- Step 3b: Quotient out `low` in original `U.π` order
    let ys := U.π.inducedList (U.lowSet α)
    have hys_set : ys.toFinset = U.lowSet α := U.π.inducedList_toFinset (U.lowSet α)
    have hys_nd : ys.Nodup := U.π.inducedList_nodup (U.lowSet α)
    let S2 : Submodule K (evalSpace K n a.tagged ℓ) := S1 ⊓ LinearMap.ker (evalMap a ys.toFinset ℓ hℓ_le)
    have hstep_lo :
        Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict S1)) ≤
        Module.finrank K (LinearMap.range ((evalMap a ys.toFinset ℓ hℓ_le).domRestrict S1)) +
        Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict S2)) := by
      have h1 := stepRank (evalMap a ys.toFinset ℓ hℓ_le) S1
      have h2 := stepRank (evalMap a Finset.univ ℓ hℓ_le) S1
      have h3 := stepRank (evalMap a Finset.univ ℓ hℓ_le) S2
      have hfin := Submodule.finrank_mono
        (show S2 ⊓ LinearMap.ker (evalMap a Finset.univ ℓ hℓ_le) ≤
          S1 ⊓ LinearMap.ker (evalMap a Finset.univ ℓ hℓ_le) from inf_le_inf_right _ inf_le_left)
      change Module.finrank K S1 =
        Module.finrank K (LinearMap.range ((evalMap a ys.toFinset ℓ hℓ_le).domRestrict S1)) +
        Module.finrank K S2 at h1
      omega
    have hlo_le : Module.finrank K (LinearMap.range ((evalMap a ys.toFinset ℓ hℓ_le).domRestrict S1)) ≤
        ∑ i ∈ U.lowSet α, bInc a (U.π.beforeEl i) i ℓ hℓ_le := by
      rw [stepRank_list_eval a ℓ hℓ_le S1 ys]
      have hsum_ys :
          (∑ i ∈ U.lowSet α, bInc a (U.π.beforeEl i) i ℓ hℓ_le) =
          ∑ k ∈ (Finset.range ys.length).attach,
            bInc a (U.π.beforeEl (ys.get ⟨k.1, Finset.mem_range.mp k.2⟩))
              (ys.get ⟨k.1, Finset.mem_range.mp k.2⟩) ℓ hℓ_le := by
        rw [← hys_set]
        let eFin : Fin ys.length ≃ ↥ys.toFinset :=
          Equiv.ofBijective
            (fun k => ⟨ys.get k, List.mem_toFinset.mpr (List.get_mem ys k)⟩)
            ⟨fun a b h => (List.nodup_iff_injective_get.mp hys_nd) (congrArg Subtype.val h),
             fun ⟨y, hy⟩ => by
               obtain ⟨k, hk⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hy)
               exact ⟨k, Subtype.ext hk⟩⟩
        rw [← Finset.sum_coe_sort ys.toFinset (fun i => bInc a (U.π.beforeEl i) i ℓ hℓ_le),
          ← Equiv.sum_comp eFin]
        let eR : Fin ys.length ≃ ↥(Finset.range ys.length) :=
          { toFun := fun k => ⟨k.1, Finset.mem_range.mpr k.2⟩
            invFun := fun k => ⟨k.1, Finset.mem_range.mp k.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact Equiv.sum_comp eR
          (fun k : ↥(Finset.range ys.length) =>
            bInc a (U.π.beforeEl (ys.get ⟨k.1, Finset.mem_range.mp k.2⟩))
              (ys.get ⟨k.1, Finset.mem_range.mp k.2⟩) ℓ hℓ_le)
      rw [hsum_ys]
      refine Finset.sum_le_sum (fun k _ => ?_)
      set i := ys.get ⟨k.1, Finset.mem_range.mp k.2⟩
      have hi_low : i ∈ U.lowSet α := by
        rw [← hys_set]; exact List.mem_toFinset.mpr (List.get_mem ys _)
      have hi_H : i ∈ U.H := (Finset.mem_filter.mp hi_low).1
      have hpre_sub : U.π.beforeEl i ⊆ U.D1 ∪ U.highSet α ∪ (ys.take k.1).toFinset := by
        intro y hy
        rw [IndexOrder.mem_beforeEl_iff] at hy
        have hyA1 : y ∈ U.D1 ∪ U.H := by
          by_contra hnot
          have hgt := split.order_A1_rest i (Finset.mem_union_right _ hi_H) y hnot
          exact lt_asymm hy hgt
        rcases Finset.mem_union.mp hyA1 with hyD1 | hyH
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyD1)
        · have hyHL : y ∈ U.highSet α ∪ U.lowSet α := by
            rw [split.split_union]; exact hyH
          rcases Finset.mem_union.mp hyHL with hyHi | hyLo
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hyHi)
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
              (mem_inducedList_take_of_lt U.π (U.lowSet α) (Finset.mem_range.mp k.2) hyLo hy))
      have hsub_dom :
          S1 ⊓ LinearMap.ker (evalMap a (ys.take k.1).toFinset ℓ hℓ_le) ≤
          LinearMap.ker (evalMap a (U.π.beforeEl i) ℓ hℓ_le) ⊓
            LinearMap.ker (targetMap a ℓ hℓ_le) := by
        intro x hx
        have hx1 := hS1_sub hx.1
        refine ⟨?_, hx1.2⟩
        funext ⟨y, hy⟩
        have hy' := hpre_sub hy
        rcases Finset.mem_union.mp hy' with hyDH | hyTake
        · exact congrFun hx1.1 ⟨y, hyDH⟩
        · exact congrFun hx.2 ⟨y, hyTake⟩
      have hrg :
          LinearMap.range ((singleMap a i ℓ hℓ_le).domRestrict
            (S1 ⊓ LinearMap.ker (evalMap a (ys.take k.1).toFinset ℓ hℓ_le))) ≤
          LinearMap.range ((singleMap a i ℓ hℓ_le).domRestrict
            (LinearMap.ker (evalMap a (U.π.beforeEl i) ℓ hℓ_le) ⊓
              LinearMap.ker (targetMap a ℓ hℓ_le))) := by
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        exact ⟨⟨x, hsub_dom hx⟩, rfl⟩
      exact Submodule.finrank_mono hrg
    -- Step 3c: Remaining kernel kills `A₁` and `P`, so has rank `≤ q_α`
    have hS2_le : Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict S2)) ≤
        U.qArm α := by
      have hS2_sub : S2 ≤ LinearMap.ker (evalMap a U.A1 ℓ hℓ_le) ⊓
          LinearMap.ker (targetMap a ℓ hℓ_le) := by
        intro x hx
        have hx1 := hS1_sub hx.1
        refine ⟨?_, hx1.2⟩
        funext ⟨y, hy⟩
        rcases Finset.mem_union.mp hy with hyD1 | hyH
        · exact congrFun hx1.1 ⟨y, Finset.mem_union_left _ hyD1⟩
        · have hyHL : y ∈ U.highSet α ∪ U.lowSet α := by
            rw [split.split_union]; exact hyH
          rcases Finset.mem_union.mp hyHL with hyHi | hyLo
          · exact congrFun hx1.1 ⟨y, Finset.mem_union_right _ hyHi⟩
          · exact congrFun hx.2 ⟨y, by rw [hys_set]; exact hyLo⟩
      have hrg_le :
          Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict S2)) ≤
          Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict
            (LinearMap.ker (evalMap a U.A1 ℓ hℓ_le) ⊓ LinearMap.ker (targetMap a ℓ hℓ_le)))) := by
        apply Submodule.finrank_mono
        rintro _ ⟨⟨x, hx⟩, rfl⟩
        exact ⟨⟨x, hS2_sub hx⟩, rfl⟩
      have hq_eq :
          Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict
            (LinearMap.ker (evalMap a U.A1 ℓ hℓ_le) ⊓ LinearMap.ker (targetMap a ℓ hℓ_le)))) =
          U.qArm α := by
        let SP := LinearMap.ker (targetMap a ℓ hℓ_le)
        have h1 := stepRank (evalMap a U.A1 ℓ hℓ_le) SP
        have h2 := stepRank (evalMap a Finset.univ ℓ hℓ_le) SP
        have h3 := stepRank (evalMap a Finset.univ ℓ hℓ_le)
          (LinearMap.ker (evalMap a U.A1 ℓ hℓ_le) ⊓ SP)
        have hcomm : SP ⊓ LinearMap.ker (evalMap a U.A1 ℓ hℓ_le) =
            LinearMap.ker (evalMap a U.A1 ℓ hℓ_le) ⊓ SP := inf_comm _ _
        have hinf : (LinearMap.ker (evalMap a U.A1 ℓ hℓ_le) ⊓ SP) ⊓
            LinearMap.ker (evalMap a Finset.univ ℓ hℓ_le) =
            SP ⊓ LinearMap.ker (evalMap a Finset.univ ℓ hℓ_le) := by
          ext x
          simp only [Submodule.mem_inf, LinearMap.mem_ker, funext_iff]
          constructor
          · rintro ⟨⟨_, hP⟩, hM⟩; exact ⟨hP, hM⟩
          · rintro ⟨hP, hM⟩; exact ⟨⟨fun ⟨e, _⟩ => hM ⟨e, Finset.mem_univ e⟩, hP⟩, hM⟩
        rw [hcomm] at h1
        have h3' : Module.finrank K ↥(LinearMap.ker (evalMap a U.A1 ℓ hℓ_le) ⊓ SP) =
            Module.finrank K (LinearMap.range ((evalMap a Finset.univ ℓ hℓ_le).domRestrict
              (LinearMap.ker (evalMap a U.A1 ℓ hℓ_le) ⊓ LinearMap.ker (targetMap a ℓ hℓ_le)))) +
            Module.finrank K ↥(SP ⊓ LinearMap.ker (evalMap a Finset.univ ℓ hℓ_le)) := by
          rw [← hinf]
          exact h3
        change _ = kRank a U.A1 ℓ hℓ_le + _ at h1
        change _ = kRank a Finset.univ ℓ hℓ_le + _ at h2
        change _ = kRank a Finset.univ ℓ hℓ_le - kRank a U.A1 ℓ hℓ_le
        omega
      omega
    omega
  exact ⟨B, rfl, rfl, rfl, rfl, rfl, hbound1, hbound2, hbound3⟩

/-! ### Contract 19/25: `gaps25` (Global trace energy and missing-target gap bounds) -/

/-- Contract 19/25: `gaps25`. Sums `positionT` to control `Λ₀ + Λ₁ ≤ 200 n^2 E_tr` and
`E_tr ≥ exp(-8 √n)(Λ₀ + Λ₁)`, and applies `highProjectionT` + `markGap` for both arms. -/
theorem gaps25 (K : Type u) [Field K] [CharZero K] (n : ℕ)
    (ι : Type v) [Fintype ι] [DecidableEq ι] (L : ι → Parent K n)
    (plan : UpstreamNumericPlan) (n3 : 3 ≤ n)
    (slot : SlotHooks K n ι L (by omega)) (dLift : GridLift K n ι L)
    (hooks : GrowthAndMarkHooks K n ι L (by omega) plan slot)
    (U : TRun K n ι L plan n3 slot dLift) :
    U.LambdaArm .ordArm + U.LambdaArm .tagArm ≤ 200 * (n : ℝ) ^ 2 * U.E_tr ∧
    Real.exp (-8 * Real.sqrt (n : ℝ)) * (U.LambdaArm .ordArm + U.LambdaArm .tagArm) ≤ U.E_tr ∧
    (∀ α : ArmT,
      (RRank (U.families α) U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ) ≤
        (L_n_cost n : ℝ) * (U.LambdaArm α + (U.qArm α : ℝ) / (endDim n : ℝ))) ∧
    (∀ α : ArmT,
      RRank (U.families α) U.A1 (lastSrc n α) (U.last_le α) ≤
        Jstar K n (by omega) * U.qArm α) := by
  have hpos := fun i hi => positionT K n ι L plan n3 slot dLift hooks U i hi
  -- Part 1: `Λ₀ + Λ₁ ≤ 200 n^2 E_tr`
  have hsum_lam : U.LambdaArm .ordArm + U.LambdaArm .tagArm ≤ 200 * (n : ℝ) ^ 2 * U.E_tr := by
    rw [← U.sum_LambdaAt_eq_LambdaArm .ordArm, ← U.sum_LambdaAt_eq_LambdaArm .tagArm,
      ← Finset.sum_add_distrib]
    unfold TRun.E_tr
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have h0 := (hpos i hi).2.2 .ordArm
    have h1 := (hpos i hi).2.2 .tagArm
    linarith
  -- Part 2: `exp(-8 √n)(Λ₀ + Λ₁) ≤ E_tr` via `TBoardScale.absorb`
  have hexp_bound : Real.exp (-8 * Real.sqrt (n : ℝ)) *
      (U.LambdaArm .ordArm + U.LambdaArm .tagArm) ≤ U.E_tr := by
    have habs : (200 : ℝ) * (n : ℝ) ^ 2 ≤ Real.exp (8 * Real.sqrt (n : ℝ)) := U.boards.absorb
    have hE_nn : 0 ≤ U.E_tr := Finset.sum_nonneg (fun i hi => (hpos i hi).2.1)
    have h1 : U.LambdaArm .ordArm + U.LambdaArm .tagArm ≤
        Real.exp (8 * Real.sqrt (n : ℝ)) * U.E_tr := by
      calc U.LambdaArm .ordArm + U.LambdaArm .tagArm
          ≤ 200 * (n : ℝ) ^ 2 * U.E_tr := hsum_lam
        _ ≤ Real.exp (8 * Real.sqrt (n : ℝ)) * U.E_tr :=
            mul_le_mul_of_nonneg_right habs hE_nn
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-8 * Real.sqrt (n : ℝ))))
    have hcan : Real.exp (-8 * Real.sqrt (n : ℝ)) * (Real.exp (8 * Real.sqrt (n : ℝ)) * U.E_tr) =
        U.E_tr := by
      rw [← mul_assoc, ← Real.exp_add, show -8 * Real.sqrt (n : ℝ) + 8 * Real.sqrt (n : ℝ) = 0 by ring,
        Real.exp_zero, one_mul]
    linarith
  -- Parts 3 & 4: Invoke `highProjectionT` + `hooks.markGap_apply` on each arm
  have hmg : ∀ α : ArmT,
      ((RRank (U.families α) U.D1 (lastSrc n α) (U.last_le α) : ℝ) / (endDim n : ℝ) ≤
        (L_n_cost n : ℝ) * (U.LambdaArm α + (U.qArm α : ℝ) / (endDim n : ℝ))) ∧
      RRank (U.families α) U.A1 (lastSrc n α) (U.last_le α) ≤
        Jstar K n (by omega) * U.qArm α := by
    intro α
    obtain ⟨B, hord, hD1, hH, hhi, hlo, _, hcap, herr⟩ :=
      highProjectionT K n ι L plan n3 slot dLift U α
    have hd_eq : Cbin n (endDeg n α) = endDim n := by
      cases α
      · rfl
      · exact U.window.ends.2.2.2.2.symm
    have hmiss : ∀ i ∈ B.split.high, (∀ t, L i t ≠ 0) ∧ ¬ slot.FullAt (L i) := by
      intro i hi
      rw [hhi] at hi
      have hiH : i ∈ U.H := (Finset.mem_filter.mp hi).1
      exact ⟨U.nz i, ((U.mem_H i).mp hiH).2.1⟩
    have hres := hooks.markGap_apply (lastSrc n α) (endDeg n α) (U.hp α) (U.he α)
      (U.families α) B (U.boards.each α) (U.qArm α) (U.thetaArm α) (U.psiArm α)
      (∑ i ∈ U.lowSet α, bInc (U.families α) (U.π.beforeEl i) i (endDeg n α) (U.end_le α))
      (U.LambdaArm α) hmiss
      (by unfold TRun.qArm TRun.A1; rw [hD1, hH])
      (by unfold TRun.thetaArm; rw [hH, hord])
      (by unfold TRun.psiArm; rw [hH, hord])
      (by rw [hlo, hord])
      (by unfold TRun.LambdaArm; rw [hd_eq])
      hcap herr
    rw [hD1, hH, hd_eq] at hres
    exact hres
  exact ⟨hsum_lam, hexp_bound, fun α => (hmg α).1, fun α => (hmg α).2⟩

end PermExit1P3C
end
