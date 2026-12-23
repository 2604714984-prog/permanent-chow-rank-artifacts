import PCore
import PermExit1.MergeHigh
import PermExit1.F3Witness
import PermExit1P3C.RunAndGrowth

/-!
Physical labels at the high positions. Choose by the dimension of the
entire image Φ at p. A saving in the ordered predecessor space is not
required for a nonzero witness. The same witnesses are then tested on
the actual high lift and on the error space in the projection statement.
-/

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
noncomputable section
namespace Paper1
open PermExit1 PermExit1.F3 Module LinearMap Finset
universe u v
variable {K : Type u} [Field K] [CharZero K] {n p ℓ : ℕ}
    {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}

section
variable {a : EvalFamily L n2} {hp : p + 2 = ℓ} {he : 1 ≤ ℓ ∧ ℓ < n}
    (B : HighData L n2 p ℓ hp he a)

/-- At the threshold itself the chosen space is zero. -/
def LabelSizes (wf : WitnessFamily B) : Prop :=
  ∀ i : B.high,
    (100 * finrank K (Phi (L i) p (by omega)) > 99 * n.choose p →
      n.choose p ≤ 100 * n ^ 5 * finrank K (wf.U i)) ∧
    (100 * finrank K (Phi (L i) p (by omega)) ≤ 99 * n.choose p →
      wf.U i = ⊥)

/-- One family, supported at individual high positions, works for all
kernel directions and physical quadrics simultaneously. -/
theorem physical_labels (miss : ∀ i ∈ B.high, ¬FullAt (L i) n2)
    (hp5 : 5 ≤ p ∧ p + 5 ≤ n)
    (short : ∀ g ∈ ({1, 2, 3} : Finset ℕ), 100 * (n - g).choose (p - 1) > n.choose p)
    (prod : ∀ e ∈ ({3, 5} : Finset ℕ), 100 * (n - e).choose p ≥ 2 * n.choose p) :
    ∃ wf : WitnessFamily B, LabelSizes B wf ∧
      ∀ (i : B.high) (u : wf.U i) (f : Op K n 1), phi (L i) 1 (by omega) f = 0 →
      ∀ Q : J_phys K n n2, B.delta f
        (tuple a (p + 2) (by omega) (B.actPack.μ₂ Q
          (B.Hlift (insertAt L B.high p (by omega) i u.val)).val)) ∈ B.derr := by
  classical
  have get (i : B.high) : ∃ U : Submodule K (Phi (L i) p (by omega)),
      ((100 * finrank K (Phi (L i) p (by omega)) > 99 * n.choose p →
        n.choose p ≤ 100 * n ^ 5 * finrank K U) ∧
       (100 * finrank K (Phi (L i) p (by omega)) ≤ 99 * n.choose p → U = ⊥)) ∧
      ∀ u ∈ U, ∀ f, phi (L i) 1 (by omega) f = 0 →
        ∀ Q : J_phys K n n2, markedWord (L i) n2 (p + 2) (by omega) f
          (quadPhi (L i) n2 p (by omega) Q u) = 0 := by
    by_cases big : 100 * finrank K (Phi (L i) p (by omega)) > 99 * n.choose p
    · obtain ⟨U, hU, hk⟩ := witness B i i.2 (miss i i.2) big hp5 short prod
      exact ⟨U, ⟨fun _ => hU, fun h => (big.not_ge h).elim⟩, hk⟩
    · refine ⟨⊥, ⟨fun h => (big h).elim, fun _ => rfl⟩, ?_⟩
      intro u hu f _ Q
      rw [(Submodule.mem_bot K).mp hu, map_zero, markedWord]
      simp
  choose U hU hk using get
  let wf : WitnessFamily B := ⟨U, hk⟩
  exact ⟨wf, hU, highEligible B wf⟩

end

open Perm86.Merge
variable [DecidableEq ι]
    {a : PermExit1P3C.EvalFamily K n ι L n2}
    {he : 1 ≤ p + 2 ∧ p + 2 < n}

/-- The actual tuple and the original projected error subspace in the
assembled two-arm proof. Multiplication by f differentiates each component. -/
def ProjectedLabels
    (B : PermExit1P3C.HighData K n ι L n2 (slots L n2) p (p + 2) rfl he a) : Prop :=
  ∃ wf : WitnessFamily (data B), LabelSizes (data B) wf ∧
    ∀ (i : (data B).high) (u : wf.U i) (f : Op K n 1), phi (L i) 1 (by omega) f = 0 →
    ∀ Q : PermExit1P3C.J_phys K n n2, (data B).delta f
      (PermExit1P3C.fullTupleMap a (p + 2) (by omega) (B.actPack.μ2 Q
        (B.Hlift (insertAt L B.split.high p (by omega) i u.val)).val)) ∈
      Submodule.map₂ (data B).delta ⊤
        (PermExit1P3C.highErr (slots L n2) a B.split.D1 B.split.high p (p + 2) rfl he B.π)

theorem projected_labels
    (B : PermExit1P3C.HighData K n ι L n2 (slots L n2) p (p + 2) rfl he a)
    (s : PermExit1P3C.BoardScale n p (p + 2))
    (miss : ∀ i ∈ B.split.high, ¬F3.FullAt (L i) n2) : ProjectedLabels B := by
  obtain ⟨wf, hs, test⟩ := physical_labels (data B) miss s.degrees.2 s.short s.products
  refine ⟨wf, hs, ?_⟩
  intro i u f hf Q
  let x := B.Hlift (insertAt L B.split.high p (by omega) i u.val)
  have h := test i u f hf (quadEquiv K n n2 Q)
  change (data B).delta f (tuple (family a) (p + 2) (by omega)
    (quadAct B.actPack (quadEquiv K n n2 Q) (Perm86.Merge.cols a p x.val))) ∈ (data B).derr at h
  rw [quadAct, actCol_eq, tuple_col] at h
  exact Submodule.map₂_le_map₂ le_rfl (error_le B) h

/-- Express the label property at the endpoint ℓ using its equality to p+2. -/
def EndpointLabels {hp : p + 2 = ℓ} {hℓ : 1 ≤ ℓ ∧ ℓ < n}
    (B : PermExit1P3C.HighData K n ι L n2 (slots L n2) p ℓ hp hℓ a) : Prop := by
  subst ℓ
  exact ProjectedLabels B

private theorem endpoint_labels {hp : p + 2 = ℓ} {hℓ : 1 ≤ ℓ ∧ ℓ < n}
    (B : PermExit1P3C.HighData K n ι L n2 (slots L n2) p ℓ hp hℓ a)
    (s : PermExit1P3C.BoardScale n p ℓ) (miss : ∀ i ∈ B.split.high, ¬F3.FullAt (L i) n2) :
    EndpointLabels B := by
  subst ℓ
  exact projected_labels B s miss

/-- The projection, its error bounds and the full-image label rule
hold for the very same data, on either arm of the actual cover run. -/
theorem labels_for_run {plan : PermExit1P3C.UpstreamNumericPlan} {n3 : 3 ≤ n}
    {lift : PermExit1P3C.GridLift K n ι L}
    (U : PermExit1P3C.TRun K n ι L plan n3 (slots L n2) lift)
    (α : PermExit1P3C.ArmT) :
    ∃ B : PermExit1P3C.HighData K n ι L (by omega) (slots L n2) (PermExit1P3C.lastSrc n α) (PermExit1P3C.endDeg n α) (U.hp α) (U.he α)
        (U.families α),
      B.order = U.π ∧
      B.split.D1 = U.D1 ∧
      B.split.H = U.H ∧
      B.split.high = U.highSet α ∧
      B.split.low = U.lowSet α ∧
      (∑ i ∈ U.highSet α,
        PermExit1P3C.vInc (U.families α) (U.π.beforeEl i) i (PermExit1P3C.lastSrc n α) (U.last_le α)) ≤
        Module.finrank K (LinearMap.range
          (PermExit1P3C.highEval (slots L n2) (U.families α) B.split.D1 B.split.high (PermExit1P3C.lastSrc n α) (U.last_le α))) ∧
      Module.finrank K (LinearMap.ker B.π) ≤ U.thetaArm α ∧
      Module.finrank K
          (PermExit1P3C.highErr (slots L n2) (U.families α) B.split.D1 B.split.high
            (PermExit1P3C.lastSrc n α) (PermExit1P3C.endDeg n α) (U.hp α) (U.he α) B.π) ≤
        PermExit1P3C.Jstar K n (by omega) * U.thetaArm α +
          (∑ i ∈ U.lowSet α,
            PermExit1P3C.bInc (U.families α) (U.π.beforeEl i) i (PermExit1P3C.endDeg n α) (U.end_le α)) +
          U.qArm α ∧ EndpointLabels B := by
  obtain ⟨B, hord, hD1, hH, hhi, hlo, hr, hcap, herr⟩ :=
    PermExit1P3C.highProjectionT K n ι L plan n3 (slots L n2) lift U α
  refine ⟨B, hord, hD1, hH, hhi, hlo, hr, hcap, herr, endpoint_labels B (U.boards.each α) ?_⟩
  intro i hi
  rw [hhi] at hi
  exact ((U.mem_H i).mp (Finset.mem_filter.mp hi).1).2.1

end Paper1
