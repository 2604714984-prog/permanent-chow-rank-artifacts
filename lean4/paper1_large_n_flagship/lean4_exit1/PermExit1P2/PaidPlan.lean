module

public import PermExit1P2.PaidCoarse
public import PermExit1P2.TinyApply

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

def readyCoarse (m : CoarseScale src n) :=
  ∀ d hd, usable (m.high d hd) ∧ fitsWindow n 3 d (m.high d hd).constants ∧ m.caps.win=16

theorem blend (src : P2NumericInterface) (x y E : ℝ) :
    ∃ p : FixedDegreePlan src 3 le_rfl,
      (∀ n h, (p.fine n h).tiny.constants.lex = Tiny.entropyRate ∧ E ≤ (p.fine n h).caps.err) ∧
      ∀ n h, readyCoarse (p.coarse rfl n h) ∧ E ≤ (p.coarse rfl n h).caps.big := by
  obtain ⟨f,k,_⟩ := fixedUniform src (b:=3) le_rfl (by norm_num : (0:ℝ)<215040)
    Tiny.entropyPositive.1 Tiny.entropyPositive.2 x y E
  obtain ⟨_,_,e,g⟩ := coarsePaid src x y E
  obtain ⟨M,h⟩ := eventually_atTop.mp g
  choose q v using h
  let p : FixedDegreePlan src 3 le_rfl := {
    N := max f.N M
    large := f.large.trans (le_max_left _ _)
    fine := fun n hn => f.fine n ((le_max_left _ _).trans hn)
    coarse := fun _ n hn => q n ((le_max_right _ _).trans hn)
    uniform := fun n m hn hm => f.uniform n m ((le_max_left _ _).trans hn) ((le_max_left _ _).trans hm)
    uniformCoarse := fun _ n m hn hm => by
      have a := v n ((le_max_right _ _).trans hn)
      have b := v m ((le_max_right _ _).trans hm)
      exact ⟨a.1.trans b.1.symm,a.2.1.same b.2.1⟩
    limit := fun ε he => by
      obtain ⟨N,l,t⟩ := f.limit ε he
      refine ⟨max N M,by omega,fun n hn => t n (by omega)⟩ }
  refine ⟨p,fun n hn => ?_,fun n hn => ?_⟩
  · have a := k n ((le_max_left _ _).trans hn)
    exact ⟨a.2.1,a.1⟩
  have a := v n ((le_max_right _ _).trans hn)
  exact ⟨a.2.2,e.trans_eq (congrArg CoarseCaps.big a.1).symm⟩

theorem fineUsable (m : MomentScale src n b) (p : prefixRoom n b sam) :
    ∀ d hd, usable (m.high d hd) := by
  obtain ⟨x,y,h⟩ := m.same
  exact fun d hd => ⟨p,(driftStar_bounds b x y).1.trans_eq (h d hd).symm,
    fun e => by linarith [Tiny.rate.2]⟩
