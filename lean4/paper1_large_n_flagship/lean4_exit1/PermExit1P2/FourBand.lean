module

public import PermExit1P2.StarRank
public import PermExit1P2.FourPlan

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Four
open _root_.Perm86.P2.Lex
universe u
variable {K : Type u} [Field K] [CharZero K] {n m s : ℕ} {I : P2BridgeInterface K m}
    {v : CommonNode I s 3} {i : Fin m} {a ε w ξ C : ℝ} {src : P2NumericInterface}

structure Window (m s : ℕ) : Prop where
  lo : 0 < s
  hi : s+3 < m
  band : ∀ j : ℕ, j < 3 → (m:ℝ)/3 ≤ (s:ℝ)+j ∧ (m:ℝ)/3 ≤ (m:ℝ)-s-j-1
  ratios : ∀ j : ℕ, j < 1 → 0 < (m:ℝ)-1-s-j ∧ ((s:ℝ)+j+1)/(m-1-s-j:ℝ) ≤ 1+1/10
  near : |(s:ℝ)/m-1/2| ≤ 1/50

theorem window (p : Room m s a) : Window m s := by
  obtain ⟨pm,_,_,_,_⟩ := p.numbers
  have f := p.near
  have l := le_abs_self ((s:ℝ)-m/2)
  have z := neg_le_abs ((s:ℝ)-m/2)
  have r := mul_le_mul_of_nonneg_right p.small.le pm.le
  have d : (1:ℝ) ≤ depth m a := by exact_mod_cast p.positive
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (0:ℝ)<s by linarith)
  · exact_mod_cast (show (s:ℝ)+3<m by linarith)
  · intro j hj
    have t : (j:ℝ) < 3 := by exact_mod_cast hj
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]
  · intro j hj
    have t : (j:ℝ) < 1 := by exact_mod_cast hj
    have g : 0 < (m:ℝ)-1-s-j := by linarith
    exact ⟨g,(div_le_iff₀ g).mpr (by linarith)⟩
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ pm];linarith
  rw [sub_le_iff_le_add,div_le_iff₀ pm];linarith

theorem firstPure (g : P2DirectionInterface I) (step : ParentAndRepinLoss v i ε) :
    nodeP (v.Y 0) i-ε ≤ nodeP (v.Y 1) i := by
  let u : CommonNode I s 1 := ⟨v.X,v.Y,fun j hj => v.inc j (by omega)⟩
  have e : ParentAndRepinLoss u i ε :=
    ⟨fun j hj => step.parent j (by omega),fun j hj => step.child j (by omega)⟩
  simpa [u] using pureGrowth g e

def difference (v : CommonNode I s 3) (i : Fin m) :=
  nodeYes (v.Y 0) i-nodeNo (v.Y 0) i

def fee (v : CommonNode I s 3) (ε : ℝ) := density (v.Y 3)-density (v.Y 0)+10*ε

theorem mixGap (g : P2DirectionInterface I) (p : Window m s) (he : 0 ≤ ε)
    (step : ParentAndRepinLoss v i ε) (act : activeSite v i) :
    0 ≤ fee v ε ∧ ∀ j ≤ 1, normalizedMix (v.Y j) i ≤ 5*max (difference v i) 0+65*fee v ε := by
  have e := (nodeCosts g v i (L:=1) (γ:=1/10) (by decide) ⟨p.lo,p.hi⟩ he step p.band p.ratios
    ⟨by simpa using p.near,by norm_num,by norm_num⟩).2.2.2.2.2
  have z : v.fee i ε = fee v ε := by
    rw [CommonNode.fee,ite_eq_left act];norm_num [fee]
  rw [z] at e
  norm_num only [Nat.cast_one,div_one] at e
  change -4*max (difference v i) 0-60*fee v ε ≤ _ at e
  have t := activeBand g step he (by decide) p.lo p.hi p.band act
  have h : errorCap m s ε 3 (v.yes i) (v.no i) = fee v ε := by
    rw [errorCap,v.weight i 3 p.lo p.hi,v.weight i 0 p.lo (by have := p.hi;omega)]
    norm_num [fee]
  have q : 0 ≤ fee v ε := h ▸ (show 0 ≤ errorCap m s ε 3 (v.yes i) (v.no i) from t.basic.2.1)
  refine ⟨q,?_⟩
  intro j hj
  have up := p.hi
  have low := p.lo
  have a := (t.upper (show j ≤ 3 by omega)).1
  rw [h] at a
  have b : nodeP (v.Y 0) i-ε ≤ nodeP (v.Y j) i := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · linarith
    exact firstPure g step
  have c := (t.upper (show 1 ≤ 3 by decide)).2.2
  rw [h,Nat.cast_one,one_mul] at c
  have f := (nodeRange (v.Y 0) i low (by omega)).2.2.2.2.1
  have y := le_max_left (difference v i) 0
  unfold CommonNode.yes at a
  unfold difference at *
  rw [(mixFormulas _ _ (by omega : 0<s+j) (by omega : s+j<m)).2.1]
  have u : ((s+j:ℕ):ℝ)/m ≤ 1 := (div_le_one (by exact_mod_cast (show 0 < m by omega))).mpr
    (by exact_mod_cast (show s+j ≤ m by omega))
  apply (mul_le_of_le_one_left
    (sub_nonneg.mpr (nodeRange (v.Y j) i (by omega) (by omega)).2.1) u).trans
  linarith only [a,e,b,c,f,y]

