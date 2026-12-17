module

public import PermExit1P2.PaidRate
public import PermExit1P2.SimultaneousPlan

@[expose] public section
noncomputable section
namespace Perm86.P2.Link
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Tall Initial Filter
open scoped Topology

def prepared {p : NumericPlan src} (a : LocalNumeric p n) :=
  let r := a.all.quad.sel.tree
  readyCoarse a.coarse ∧ (∀ d hd, usable (r.threeFine.high d hd)) ∧
    (∀ d hd, usable (r.longFine.high d hd)) ∧ Tiny.used.{u} r.threeFine.tiny ∧
    Four.applied.{u} r.opening.gap ∧
    Four.applied.{u} (p.end.base.four n ((le_max_left _ _).trans r.time.2)) ∧
    appliesToTrees.{u} a.all.quad.sel ∧ appliesToLeaves.{u} a.all.quad ∧ Ending.paid a.all

def charge (e : EndPlan src) := max (max 1 (quadPrice e)) (Ending.rate e+1)

theorem together (hj : JohnsonNumbers src) (j : Four.Johnson src) (x y E : ℕ → ℝ) :
    ∃ p : NumericPlan src, (∀ n h, (p.at n h).C_ret = charge p.end) ∧
      ∃ N ≥ p.N, ∀ n ≥ N, ∃ a : LocalNumeric p n, E 3 ≤ a.coarse.caps.big ∧ prepared.{u} a := by
  obtain ⟨p,c,k,N,h,z⟩ := simultaneous.{u} hj j x y E charge fun _ =>
    ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _)⟩
  have a : Ending.rate p.end < (p.at p.N le_rfl).C_ret := by
    rw [c]
    exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  obtain ⟨M,v⟩ := eventually_atTop.mp (Ending.payEventually p a)
  refine ⟨p,c,max M N,by omega,fun n hn => ?_⟩
  obtain ⟨b,d,l,q,t,u,w,g,f⟩ := z n (by omega)
  exact ⟨b,l,d,q,t,u,w,k n _,g,f,v n (by omega) b.large⟩
