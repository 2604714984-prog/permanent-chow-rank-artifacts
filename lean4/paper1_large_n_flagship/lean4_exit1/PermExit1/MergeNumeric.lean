module

public import PermExit1.MergePlan
public import PermExit1P3
public import PermExit1P2.GFine

set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Perm86.Merge.W
open PermExit1P3 P2.Ground Real
universe u

def fixedAt (b : ℕ) (hb : 3 ≤ b) : P2.FixedDegreePlan source b hb :=
  if _e : b = 3 then by subst b; exact plan.{u}.end.base.three
  else Classical.choose (P2.part2_2.{u} b hb)

def coarseAt := (chosen start.{u} le_rfl).coarse

def costsFor (b : ℕ) (hb : 3 ≤ b) : FixedCaps :=
  let p := fixedAt.{u} b hb
  let m := p.fine p.N le_rfl
  let a := coarseAt.{u}
  { C := m.caps.C
    K := m.caps.K
    root := m.root
    big := a.caps.big
    d₃ := m.drift
    d₅ := (m.high 5 (Or.inr rfl)).prefix.drift
    coarse₃ := (a.high 3 (Or.inl rfl)).prefix.drift
    coarse₅ := (a.high 5 (Or.inr rfl)).prefix.drift
    bad n := if hn : p.N ≤ n then (p.fine n hn).badRatio else 0 }

def prices (b : ℕ) : FixedCaps :=
  if hb : 3 ≤ b then costsFor.{u} b hb else costsFor.{u} 3 le_rfl

def fixed : FixedSpec where
  caps := prices.{u}
  fine n b c d := ∃ m : P2.MomentScale source n b, m.caps.C = c.C ∧ m.caps.K = c.K ∧
    m.root = c.root ∧ m.badRatio = c.bad n ∧ ∀ k hk, (m.high k hk).prefix.drift = d
  coarse n c d := ∃ a : P2.CoarseScale source n, a.caps.big = c.big ∧
    ∀ k hk, (a.high k hk).prefix.drift = d
  valid := by
    intro b hb
    simp only [prices,dite_eq_left hb,costsFor]
    let p := fixedAt.{u} b hb
    have v := (p.fine p.N le_rfl).positive
    exact ⟨v.2.2.1,v.2.2.2.2.2⟩
  limit := by
    intro b hb ε he
    let p := fixedAt.{u} b hb
    obtain ⟨N,hN,t⟩ := p.limit ε he
    refine ⟨N,fun n hn => ?_⟩
    simp only [prices,dite_eq_left hb,costsFor]
    rw [dite_eq_left (show (fixedAt.{u} b hb).N ≤ n from hN.trans hn)]
    exact t n hn
  moment := by
    intro b hb
    simp only [prices,dite_eq_left hb,costsFor]
    let p := fixedAt.{u} b hb
    let m := p.fine p.N le_rfl
    refine ⟨p.N,fun n hn => ⟨p.fine n hn,?_,?_,?_,?_,?_⟩⟩
    · exact congrArg P2.MomentCaps.C (p.uniform n p.N hn le_rfl).1
    · exact congrArg P2.MomentCaps.K (p.uniform n p.N hn le_rfl).1
    · unfold P2.MomentScale.root
      rw [(p.uniform n p.N hn le_rfl).1,(p.uniform n p.N hn le_rfl).2.1]
    · rw [dite_eq_left (show (fixedAt.{u} b hb).N ≤ n from hn)]
    · intro k hk
      change _ = drift b m.drift (m.high 5 (Or.inr rfl)).prefix.drift
      obtain ⟨x,y,a⟩ := m.same
      rw [drift,← m.driftBound.2,max_self,max_eq_left m.driftBound.1,
        (p.uniform n p.N hn le_rfl).2.2 k hk |>.2]
      exact (a k hk).trans (a 3 (Or.inl rfl)).symm
  largeHead := by
    refine ⟨start.{u},fun n hn => ?_⟩
    let m := (chosen n hn).coarse
    have q : m.caps.big = coarseAt.{u}.caps.big := (big_eq hn).symm
    refine ⟨⟨m,q,?_⟩,⟨⟨m.caps.big,m.trace.2.2.1,?_,m.absorb.2⟩,q⟩⟩
    · intro k hk
      have e : (m.high k hk).prefix.drift = (coarseAt.{u}.high k hk).prefix.drift :=
        ((plan.{u}.end.base.three.uniformCoarse rfl _ _ _ _).2 k hk).2
      obtain ⟨x,y,a⟩ := coarseAt.{u}.same
      change _ = drift 3 (coarseAt.{u}.high 3 _).prefix.drift (coarseAt.{u}.high 5 _).prefix.drift
      rw [e,a k hk,drift,a 3 (Or.inl rfl),a 5 (Or.inr rfl),max_self,
        max_eq_left (P2.driftStar_bounds ..).1]
    · rw [show (-1/4+1/20:ℝ) = -1/5 by norm_num]
      exact m.absorb.1

def four : FourSpec fixed.{u} where
  gap := plan.{u}.end.base.caps.bias
  positive := (plan.{u}.end.base.uniform _ le_rfl).2.1
  four n ξ k g := ∃ x, 0 < x ∧ x ≤ ξ ∧ ∃ t : P2.FourScale source n (P2.sam/2) x k,
    g ≤ t.constants.gap
  johnson := by
    let p := plan.{u}.end.base
    have b : density fixed.{u} = min (1/4) (exp (-p.caps.logRoot)) := by rw [p.logSource];rfl
    have e : (fixed.{u}.caps 3).K = p.caps.K := p.root.1.symm
    rw [b,e]
    exact ⟨p.N,fun n hn => ⟨p.caps.density,p.root.2.2.1,p.root.2.2.2,p.four n hn,
      (p.uniform n hn).2.2⟩⟩

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
def tracePlan : TraceSpec where
  pair x := source.tracePair 2 x 16 4
  positive x hx := (source.tracePos 2 x 16 4 (by decide) hx (by norm_num) (by norm_num)).1
  valid x c m := ∀ n ≥ m, ∀ N j l : ℕ,
    (n:ℝ)/2 ≤ N ∧ N ≤ 2*n ∧ j+2 ≤ N ∧
      |(j:ℝ)-N/2| ≤ 16*(n:ℝ)^(3/4:ℝ) ∧ 4 < l ∧
      log n ≤ (l:ℝ) ∧ (l:ℝ) ≤ 4*√n*log n →
    ∀ (S : P1.SpectralData N 2 j x) (P : P1.LayerOp N j), P1.Projector P →
      ‖P1.normalized (P*S.residual)‖ ≤
        P1.relativeError N j l c (P1.densityOf P.mulVecLin.range) (P1.meanMix P) ∧
      ‖P1.normalized S.residual‖ ≤ c*((l:ℝ)/N)^2
  trace := by
    intro x hx
    have p : 0 < x ∧ 0 < (16:ℝ) ∧ 0 < (4:ℝ) := ⟨hx,by norm_num,by norm_num⟩
    have e : source.tracePair 2 x 16 4 = P1.chosenPair 2 (by decide) x 16 4 p :=
      dite_eq_left (And.intro (by decide : 1 ≤ 2) p)
    rw [e]
    exact (P1.traceBounds 2 (by decide) x 16 4 p).choose_spec.2.choose_spec.2

end Perm86.Merge.W
