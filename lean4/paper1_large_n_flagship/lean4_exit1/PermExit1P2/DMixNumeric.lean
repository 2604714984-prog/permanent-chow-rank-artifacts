module

public import PermExit1P2.DModelJohnson
public import PermExit1P2.DPhysical
public import PermExit1.F3Rat

@[expose] public section
noncomputable section
namespace Perm86.P2.DMix
open Finset

/-- 高次支所需的有理阈值及真实迹常数。四层支使用实际谱参数。 -/
def seed : P2NumericInterface where
  NZ := Classical.choose PermExit1.F3.rationalZ.2
  rationalZ := by
    obtain ⟨hN,H⟩ := Classical.choose_spec PermExit1.F3.rationalZ.2
    refine ⟨PermExit1.F3.rationalZ.1,hN,fun n hn => ⟨(H n hn).1,fun d hd => (H n hn).2 d ?_⟩⟩
    simpa only [mem_insert, mem_singleton, oddDegree] using hd
  tracePair := Physical.price
  tracePos d c w M hd hc hw hM := by
    rw [Physical.price,dite_eq_left ⟨hd,hc,hw,hM⟩]
    exact P1.chosenPairPos d hd c w M ⟨hc,hw,hM⟩
  johnsonTriple := Bill.triple

end Perm86.P2.DMix
