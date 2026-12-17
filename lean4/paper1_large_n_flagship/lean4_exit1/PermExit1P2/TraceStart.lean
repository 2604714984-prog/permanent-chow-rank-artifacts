module

public import PermExit1P2.TraceBudget
public import PermExit1P2.CrossPlan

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

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {p : NumericPlan src}

theorem coarseStart (a : LocalNumeric p n) (u : prepared.{u} a)
    (A : LocalInput I L n2) (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (nested : Quad.Nested L A.J) (prod : Tall.Product I) (g : Grading I) (odd : g.OddInput src A) :
    (Test2 L → SmallAll A) ∧ (¬Test2 L → ∃ Y : Maximizer A 0, ∃ d, ∃ hd : oddDegree d,
      ∃ Z t r H, let h := a.coarse.high d hd;
        Certificate g Y h Z t r H ∧ fitsWindow n 3 d h.constants ∧
        0 ≤ pot A Y.Y 3 (1/32) 0 ∧
        pot A Y.Y 3 (1/32) 0 + density A.Y_in-density (A.image A.Y_in) ≤
          deficit A Y.Y h Z+(75694080*log n+h.constants.iter)/n) := by
  let s := a.all.quad.sel.tree.raised
  refine ⟨(part2_1 A s cols).1,fun fail => ?_⟩
  obtain ⟨Y,_⟩ := maximizer A 0
  obtain ⟨d,hd,Z,t,r,H,k⟩ := highDegree14 Y fail (b:=3) le_rfl le_rfl
    (Or.inl rfl) a.coarse.high (fun d hd => (u.1 d hd).1) s cols laws
    (Tiny.physicalRank cols laws) nested prod g odd
  refine ⟨Y,d,hd,Z,t,r,H,k,(u.1 d hd).2.1,firstPos (a.coarse.high d hd).prefix laws _,?_⟩
  have q := coarseGap Y k
  have w := Y.optimal A.Y_in le_rfl
  simp only [LocalInput.score,add_zero,one_mul] at w
  rw [add_div]
  linarith only [w,q,coarseShift s fail]

theorem fineStart (B : StrictMax A) (hb : 3 ≤ b) (m : MomentScale src n b)
    (fit : ∀ d hd, usable (m.high d hd)) {x : ℝ} (sample : SampleScale n x)
    (cols : ColumnLaws I L) (laws : P2SliceInterface A) (nested : Quad.Nested L A.J)
    (prod : Tall.Product I) (g : Grading I) (odd : g.OddInput src A) :
    ∃ d, ∃ hd : oddDegree d, ∃ Z t r H, let h := m.high d hd;
      Certificate g B.Y h Z t r H ∧ H=∅ ∧ 0 ≤ pot A B.Y.Y b sam 0 ∧
        pot A B.Y.Y b sam 0+density B.Y.Y-density (A.image B.Y.Y) ≤
          deficit A B.Y.Y h Z+(1+2*h.constants.iter)*(density B.Y.Y/n) := by
  obtain ⟨d,hd,Z,t,r,H,k⟩ := highDegree14 B.Y B.fail hb (by positivity) (.inr ⟨rfl,B.small⟩)
    m.high fit sample cols laws (Tiny.physicalRank cols laws) nested prod g odd
  have y := k
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,l,_⟩ := y
  refine ⟨d,hd,Z,t,r,H,k,l B.small rfl,firstPos (m.high d hd).prefix laws _,?_⟩
  linarith only [fineGap k,tinyShift B sample cols _ (fit d hd)]
