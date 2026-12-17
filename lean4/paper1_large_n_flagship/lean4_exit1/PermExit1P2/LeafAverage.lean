module

public import PermExit1P2.PaidRate

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Starting Quad Filter
open scoped Topology

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {z : EndPlan src} {r : ReturnScale n z}
    {η : Flags n} {t : ℕ} {tree : ReadTree A B r.quad.sel.tree.config}

theorem averageAndTail (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    (nested : Nested L A.J) (sq : SquareProduct I) (p : paid r)
    (three : TableLaw tree r.quad.sel.tree.threeFine) (long : TableLaw tree r.quad.sel.tree.longFine)
    (good : Good r.quad.sel.tree L tree.openSites η) (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (score : tree.costAt t η ≤ z.base.caps.read*z.span.excess+r.quad.sel.tree.selectionError) :
    let k := atTime r.quad t
    let w := tree.flow η
    ∃ F : Flags n → Flags n, (∀ W, Leaf (a:=r.quad) tree η k (w.follow W k) (F W)) ∧
      fixedMean univ (fun W => loss (w.follow W k) (F W)) A.s ≤
        (2/n:ℝ)*unitCost z*tree.skipTotal t η+r.residual/n ∧
      fixedMean univ (fun W => stopped (w.follow W k)) A.s+
        fixedMean univ (fun W => extra (w.follow W k) (F W)) A.s ≤ r.exception := by
  intro k w
  have h := (scoreBudget r.quad.sel tree three ht score).1
  obtain ⟨F,y,c⟩ := selected r.quad tree cols laws alg f nested sq three long good ht score
  have hu : k ≤ r.quad.T := Nat.add_le_add_left (mem_Ico.mp ht).2.le _
  exact ⟨F,y,c.trans (p _ h),unionCost tree laws η hu F (fun W => (y W).2.2.1)⟩
