module

public import PermExit1P2.History

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

open Module Submodule
universe u
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n}

variable {A : LocalInput I L n2} {B : StrictMax A} {src : P2NumericInterface}
    {e : EndPlan src} {r : TreeScale n e}

/-- 将开头的强制读与后续试读区分，按全部未揭示位枚举原样本。 -/
def CylinderLaw (tree : ReadTree A B r.config) :=
  ∀ (ω : Sample n A.s) (t : ℕ),
    let c := tree.record ω t
    let p := e.span.rate
    (∀ η : Sample n A.s, tree.agrees ω η t ↔ c.matchesSample η.1 η.2.val) ∧
    (∀ η : Sample n A.s, tree.agrees ω η t → tree.run η t = tree.run ω t) ∧
    (∑ U ∈ c.freeFlags.powerset, ∑ _V ∈ c.patterns, c.atom p U) = c.mass p ∧
    (0 < c.mass p → ∀ U ∈ c.freeFlags.powerset,
      c.atom p U/c.mass p = c.flagLaw p U*(c.patterns.card:ℝ)⁻¹)

def LivePinLaw (r : TreeScale n e) (L : Parent K n) :=
  ∀ R : Finset (Fin n), R.card ≤ r.T → forcedMean L R r.rates.ρ ≤ r.rates.stop →
    ∀ q : ℕ, 0 < q → q+1 ≤ r.rates.reserve n →
    let U := forcedMean L R r.rates.ρ
    let cap := 32*U/(r.rates.ρ^2*n)
    zeroSites L R = ∅ ∧ defectMean L R q/q ≤ cap ∧
      (∀ i ∉ R, defectMean L (insert i R) q/q ≤ cap) ∧ cap ≤ 8/(25*(n:ℝ))

def TableLaw (tree : ReadTree A B r.config) {b : ℕ} (m : MomentScale src n b) :=
  ∀ ξ : Flags n, ∀ t ≤ r.T,
    let w := tree.flow ξ
    (∀ v, w.reached t v → -(b:ℝ)/n ≤ v.gap b) ∧
    fixedMean univ (fun W => |(w.follow W t).gap b|) A.s ≤
      (2*m.caps.K+2*b+4)/n ∧
    ∑ i ∈ range t, fixedMean univ (fun W => w.pay (w.follow W i)) A.s ≤ e.base.caps.read

theorem everyTableWithRoots (r : TreeScale n e) (tree : ReadTree A B r.config)
    (laws : P2SliceInterface A) (b : ℕ) (_hb : b=3 ∨ b=e.span.L+3)
    (start₃ : RootCap (tree.flow ∅) r.threeFine)
    (start : b=e.span.L+3 → RootCap (tree.flow ∅) r.longFine) :
    CylinderLaw tree ∧ LivePinLaw r L ∧
    (b=3 → TableLaw tree r.threeFine) ∧ (b=e.span.L+3 → TableLaw tree r.longFine) := by
  refine ⟨?_,liveLoss r L,?_,?_⟩
  · intro ω t
    exact ⟨fun η => tree.agrees_iff ω η t, fun η h => tree.replay ω η h,
      (tree.record ω t).cylinderMass _,fun hp _ hu => (tree.record ω t).conditional _ hp hu⟩
  · intro _ ξ t ht
    have h := tree.validFlow laws ξ (show 1 ≤ 3 by decide) (by omega)
    obtain ⟨a,d⟩ := h.budget start₃.1 (by decide) r.threeFine.driftBound.1
      start₃.2 r.discount.1 t ht
    refine ⟨h.lower start₃.1 ht, (tree.answerLaw ξ h t ht (fun v => |v.gap 3|)).trans_le a, ?_⟩
    push_cast at d
    apply le_trans _ (d.trans_eq r.readCost)
    exact sum_le_sum fun i hi =>
      (tree.answerLaw ξ h i ((mem_range.mp hi).le.trans ht) (tree.flow ξ).pay).le
  · intro h ξ t ht
    obtain ⟨g,_,a,d⟩ := allTables r tree laws start₃ (start h) ξ t ht
    refine ⟨fun v hv => ?_,?_,d⟩
    · simpa using (g v hv).2
    · push_cast
      exact a
