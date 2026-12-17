module

public import PermExit1P2.DOutAggregate
public import PermExit1P2.DMixPattern
public import PermExit1P2.DOutStake

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical

universe u
variable {K : Type u} [Field K] {n s : ℕ} {L : Parent K n} {src : P2NumericInterface}

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {z : EndPlan src} {r : ReturnScale n z}
    {η : Flags n} {t : ℕ} {tree : ReadTree A B r.quad.sel.tree.config}
    {v : Cursor K n A.s}

open Quad Starting
variable {H F : Flags n} {Z : Space K n (A.s+2)} {D : ℝ}

def traceDebit (C D : ℝ) (v : Cursor K n s) :=
  4*C/n*Starting.mass v + 2*D*(logProducts n/n) + 4*D*alphaMix n*DMix.localMix 0 v

theorem tracePos (laws : P2SliceInterface A) (hd : 0 < D)
    (hv : (tree.flow η).reached t v) (ht : t ≤ r.quad.T) :
    0 ≤ traceDebit z.quadratic.trace D v := by
  have k := z.trace.2.2
  have l : 0 ≤ log n := by linarith [r.quad.sel.tree.raised.logHuge]
  have m : 0 ≤ DMix.localMix 0 v :=
    div_nonneg (sum_nonneg fun _ _ => DMix.tau_nonneg _ _) (by positivity)
  have q := Lex.supportCap (tree.common laws η hv 0).1
  have h := (actualRoom hv ht).2.2
  have y : 0 < (v.m.choose v.occupation:ℝ) := by
    exact_mod_cast Nat.choose_pos (show v.occupation ≤ v.m by omega)
  have b : 0 ≤ Starting.mass v := le_min (by unfold Cursor.level dim;positivity)
    (sub_nonneg.mpr ((div_le_one y).mpr q))
  unfold traceDebit alphaMix logProducts power
  positivity

set_option maxHeartbeats 700000 in
theorem compareLeaf (price : src.tracePair = Physical.price)
    (laws : P2SliceInterface A) (sq : SquareProduct I)
    (h : joint tree η t v Z) (ht : t ≤ r.quad.T)
    (a : Leaf (a:=r.quad) tree η t v H)
    (hd : 0 < D) (cp : windowPrice n z.quadratic.trace D) :
    adjusted v H - traceDebit z.quadratic.trace D v - 2*tailDebit v H ≤ outLevel v Z := by
  have hv := jointReached h
  have supp := (tree.common laws η hv 0).1
  have x := (room hv ht).1
  obtain ⟨lo,hi,_⟩ := r.quad.room _ _ x
  change r.quad.hMax+2 ≤ v.occupation at lo
  change r.quad.hMax+2+v.occupation ≤ v.m at hi
  have hs := a.1
  have hc := a.2.2.1
  have small := a.2.2.2.2.1
  have e : v.Rᶜ.card = v.m := by rw [card_compl,Fintype.card_fin];rfl
  have pi := weightsOne hs (show H.card ≤ v.occupation by omega) (by omega)
  have q := DMix.weightedTau (v.pieces 0) hs (by omega) (by
    rw [card_sdiff_of_subset hs] at small
    have := v.remaining
    omega) v.occupation
  rw [e] at pi q
  let p := fun F : Flags n => pWeight v.m v.occupation H.card F.card
  let p' := fun F : Flags n => pWeight v.m (v.occupation+2) H.card F.card
  have o (F : Flags n) (hf : F ∈ H.powerset) : 0 ≤ p F ∧ 0 ≤ p' F ∧ p' F ≤ 2*p F := by
    have z := card_le_card (mem_powerset.mp hf)
    refine ⟨by unfold p pWeight;positivity,by unfold p' pWeight;positivity,?_⟩
    unfold p' p
    rw [pRatio (by omega) (by omega) z,mul_comm]
    exact mul_le_mul_of_nonneg_right (ratioBand r x hc
      ⟨by positivity,by exact_mod_cast z⟩).2 (by unfold pWeight;positivity)
  let C := z.quadratic.trace
  have k : 0 < C := z.trace.2.2
  let g := fun F => 2*C/n*min (inD v H F) (1-inD v H F)+D*(logProducts n/n)+
    D*alphaMix n*atomMix v H F
  have eq (F) : g F = traceCost C D v H F := by unfold g traceCost;ring
  have cmp (F) (hf : F ∈ H.powerset) : inD v H F ≤ outD v H F Z+g F+(stopped v+atomFailure v H F) := by
    rw [eq]
    exact atomBound price laws sq h ht a (mem_powerset.mp hf) hd cp
  have pos (F) (hf : F ∈ H.powerset) : 0 ≤ g F+(stopped v+atomFailure v H F) := by
    rw [eq]
    exact add_nonneg (traceCostPos k hd _ _ _ (inBand supp hs (mem_powerset.mp hf) (by omega)))
      (add_nonneg (by unfold stopped bad;split <;> norm_num)
        (by unfold atomFailure bad;split <;> norm_num))
  have u := transferSums H.powerset p p' (inD v H) (fun F => outD v H F Z)
    (atomMix v H) (atomFailure v H) (2*C/n) (D*(logProducts n/n)) (D*alphaMix n) (stopped v)
    (by positivity) (by unfold alphaMix power;positivity) o pi pos cmp (M:=DMix.localMix 0 v) q
  dsimp only [p,p'] at u
  rw [adjustedNorm v H (by omega) (by omega),outputNorm v H Z (by omega) (by omega),
    bottomNorm v H (by omega),patternFailure v hs (by omega) (by omega)] at u
  have id : traceDebit C D v = 2*(2*C/n)*min (bottom v) (1-bottom v) +
      2*(D*(logProducts n/n))+4*(D*alphaMix n)*DMix.localMix 0 v := by
    unfold traceDebit Starting.mass bottom
    ring
  rw [id]
  exact u
