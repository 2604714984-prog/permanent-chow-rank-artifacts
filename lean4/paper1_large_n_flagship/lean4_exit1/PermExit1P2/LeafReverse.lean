module

public import PermExit1P2.LeafReserve
public import PermExit1P2.OpeningWinner

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex
open Starting Quad

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {v : Cursor K n A.s}
    {z : EndPlan src} {a : QuadScale n z} {η : Flags n} {t : ℕ}
    {tree : ReadTree A B a.sel.tree.config}

set_option maxHeartbeats 650000 in
theorem reverseAt (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    (hv : (tree.flow η).reached t v) (ht : t ≤ a.T)
    (good : Good a.sel.tree L tree.openSites η)
    (r : reachable n a.T v.m v.occupation) (e : Labels v.R v.m)
    (h : v.hits.card ≤ A.s) (i : Fin v.m) :
    let V := (v.pieces 0).map (e.read K v.subset
      (by unfold Cursor.occupation;omega : v.hits.card+v.occupation=A.s+0));
    -(1+3/(z.span.L:ℝ))*max (v.delta (e.f i) 0) 0-60*v.shifted (z.span.L+3) ≤
      nodeP V i-nodeV V i := by
  let b := z.span.L+3
  let l := a.sel.tree
  obtain ⟨J,g,d⟩ := alg.1 v.m
  have hs := tree.common laws η hv
  let W := e.node h hs J f g b
  have time : v.R.card ≤ l.T := (Nat.le_add_right _ _).trans
    (((tree.flow η).reachedTime (by simp [ReadTree.flow,ReadTree.root]) hv).2.trans ht)
  have pass := (tree.goodLive good hv ht).2
  have p := sparse l L v.R time pass W.X v.remaining
    (e.average _ (Tiny.physicalRank cols laws) _)
  have nz : activeSite W i := (p 1 (by omega) l.reserve.1).1 i
  have st : StepRoom n v.m v.occupation b (l.rates.reserve n) :=
    l.stepRoom A.valid.2 time (card_le_card v.subset) le_rfl
  obtain ⟨lo,hi,_,band⟩ := st
  have step : ParentAndRepinLoss W i (1/(n:ℝ)) := by
    apply localLoss g (alg.2 _ _) lo hi
    intro k u hk hu hu' R hr
    have ds := l.reserveSpan (b:=b) A.valid.2 time (card_le_card v.subset) le_rfl
    have q : 0 < adjacentSize k u ∧ adjacentSize k u+1 ≤ l.rates.reserve n := by
      unfold Cursor.occupation Cursor.m at *
      unfold adjacentSize
      split <;> omega
    obtain ⟨_,y,y'⟩ := p _ q.1 q.2
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact y
    exact y' i
  have u := (a.room _ _ r).2.2
  have cost := (nodeCosts d W i ⟨z.order.1,by unfold b;omega⟩ ⟨lo,hi⟩ (by positivity) step
     (fun j hj => ⟨(band j hj).1,(band j hj).2.1⟩) u.2 ⟨u.1,by positivity,le_rfl⟩).2.2.2.2.2
  obtain ⟨q₁,q₂⟩ := atNode e h hs J f g b
  have fee : W.fee i (1/(n:ℝ)) = v.shifted b := by
    rw [CommonNode.fee,ite_eq_left nz,add_zero]
    unfold W
    rw [q₁,q₁]
    simp only [Cursor.shifted,Cursor.gap,mul_one_div]
  have eq : W.yes i 0-W.no i 0=v.delta (e.f i) 0 := q₂ i
  rw [fee,eq] at cost
  exact cost
