module

public import PermExit1P2.DOutNormalize
public import PermExit1P2.DMixNode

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
theorem finalTau (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    (hv : (tree.flow η).reached t v) (ht : t ≤ a.T)
    (good : Good a.sel.tree L tree.openSites η)
    (r : reachable n a.T v.m v.occupation) (e : Labels v.R v.m)
    (h : v.hits.card ≤ A.s) (i : Fin v.m) :
    (tau (v.pieces 0) (e.f i))/v.m.choose v.occupation ≤
      80*(stake v (e.f i)+readLoss v) := by
  let b : ℕ := 3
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
    l.stepRoom A.valid.2 time (card_le_card v.subset) (by unfold b;omega)
  obtain ⟨lo,hi,_,band⟩ := st
  have step : ParentAndRepinLoss W i (1/(n:ℝ)) := by
    apply localLoss g (alg.2 _ _) lo hi
    intro k u hk hu hu' R hr
    have ds := l.reserveSpan (b:=b) A.valid.2 time (card_le_card v.subset) (by unfold b;omega)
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
  have wide : (1:ℝ) ≤ z.span.L := by exact_mod_cast z.order.1
  have edge : 0 < (z.span.L:ℝ) := by linarith
  have price (x : ℝ) (hx : 0 < x) : 1/(x*z.span.L:ℝ) ≤ 1/(x*(1:ℕ):ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by rw [Nat.cast_one,mul_one];exact le_mul_of_one_le_right hx.le wide)
  have cost := (nodeCosts d W i (L:=1) ⟨le_rfl,by unfold b;omega⟩ ⟨lo,hi⟩ (by positivity) step
     (fun j hj => ⟨(band j hj).1,(band j hj).2.1⟩) (fun j hj => u.2 j (hj.trans_le z.order.1))
     ⟨u.1.trans (price _ (by norm_num)),by positivity,price _ (by norm_num)⟩).2.2.1
  obtain ⟨q₁,q₂⟩ := atNode e h hs J f g b
  have fee : W.fee i (1/(n:ℝ)) = v.shifted b := by
    rw [CommonNode.fee,ite_eq_left nz,add_zero]
    unfold W
    rw [q₁,q₁]
    simp only [Cursor.shifted,Cursor.gap,mul_one_div]
  have eq : W.yes i 0-W.no i 0=v.delta (e.f i) 0 := q₂ i
  rw [fee,eq] at cost
  have mix (j : ℕ) : normalizedMix (W.Y j) i =
      tau (v.pieces j) (e.f i)/v.m.choose (v.occupation+j) := by
    change tau ((v.pieces j).map (e.read K v.subset
      (by unfold Cursor.occupation;omega : v.hits.card+(v.occupation+j)=A.s+j))) i /
        v.m.choose (v.occupation+j) = _
    rw [DMix.tau_read e _ _ _ (hs j).1]
  rw [mix 0,mix b,Nat.add_zero v.occupation] at cost
  have t₁ : v.shifted b ≤ readLoss v := by
    unfold b Cursor.shifted readLoss
    norm_num
    exact le_abs_self _
  have t₂ : 0 ≤ tau (v.pieces b) (e.f i)/v.m.choose (v.occupation+b) :=
    div_nonneg (DMix.tau_nonneg _ _) (by positivity)
  unfold stake
  linarith only [cost,t₁,t₂,le_max_right (-v.delta (e.f i) 0) 0,
    abs_nonneg ((W.yes i b-W.no i b)-v.delta (e.f i) 0)]


def stakes (v : Cursor K n s) := ∑ i ∈ v.Rᶜ, stake v i

theorem mixByStake (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    (hv : (tree.flow η).reached t v) (ht : t ≤ a.T)
    (good : Good a.sel.tree L tree.openSites η) :
    DMix.localMix 0 v ≤ 160/(n:ℝ)*stakes v+80*readLoss v := by
  obtain ⟨r,h⟩ := room hv ht
  obtain ⟨e⟩ := Labels.make v.R
  have g (i) (hi : i ∈ v.Rᶜ) : tau (v.pieces 0) i/v.m.choose v.occupation ≤
      80*(stake v i+readLoss v) := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp (show i ∈ univ.map e.f from e.onto.symm ▸ hi)
    exact finalTau cols laws alg f hv ht good r e h j
  have k := sum_le_sum g
  have eq : v.Rᶜ.card = v.m := by rw [card_compl,Fintype.card_fin];rfl
  rw [← mul_sum,sum_add_distrib, sum_const,nsmul_eq_mul,eq] at k
  simp only [div_eq_mul_inv,← sum_mul] at k
  have t₁ := (tree.flow η).reachedTime (by simp [ReadTree.flow,ReadTree.root]) hv
  have h₁ : 2*a.T ≤ n := a.size.1
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have m : (n:ℝ) ≤ 2*v.m := by exact_mod_cast (show n ≤ 2*v.m by have := v.remaining;omega)
  have hm : 0 < (v.m:ℝ) := by linarith
  have q : 80/(v.m:ℝ) ≤ 160/(n:ℝ) := (div_le_div_iff₀ hm hn).mpr (by linarith)
  have u : 0 ≤ stakes v := sum_nonneg fun _ _ => le_max_right _ _
  unfold DMix.localMix
  rw [← div_eq_mul_inv] at k
  rw [mul_comm (v.m:ℝ),div_mul_eq_div_div]
  apply le_trans (div_le_div_of_nonneg_right k hm.le)
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_right q u) le_rfl)
  unfold stakes
  field_simp

