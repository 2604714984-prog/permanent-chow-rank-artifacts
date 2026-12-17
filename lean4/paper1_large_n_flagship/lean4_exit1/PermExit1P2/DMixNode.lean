module

public import PermExit1P2.DMix
public import PermExit1P2.OpeningWinner

@[expose] public section
noncomputable section
namespace Perm86.P2.DMix
open Real Finset Module Submodule
open _root_.Perm86.P2.Lex
open Starting Initial
open scoped Classical
universe u
variable {K : Type u} [Field K] {n s m b t j : ℕ} {c : ℝ}
  {L : Parent K n} {R : Flags n}

theorem pinnedSize (p : PrefixScale n b c) (w : prefixRoom n b c)
    (r : reachable n (prefixLimit n) m s) (k u : ℕ) (hk : k=m ∨ k=m-1)
    (hu : s-1 ≤ u) (hu' : u < s+b) :
    0 < adjacentSize k u ∧ adjacentSize k u + 1 ≤ halfSample n c := by
  obtain ⟨l,d,z,t,y,j,e,f⟩ := r
  have hc : 0 < c := by rcases p.fixed.2 with h|h <;> linarith [samHalfRange.1]
  have a : 0 ≤ power n 3 4 := by unfold power;positivity
  have q : 0 ≤ power n 19 20 := by unfold power;positivity
  have l₀ : (l:ℝ) ≤ 3*power n 19 20 :=
    (show (l:ℝ) ≤ prefixLimit n by exact_mod_cast t).trans (Nat.floor_le (by positivity))
  have u₁ : (s:ℝ) ≤ u+1 := by exact_mod_cast (show s ≤ u+1 by omega)
  have u₂ : (u:ℝ) ≤ (s:ℝ)+b := by exact_mod_cast hu'.le
  have z₁ : (z:ℝ) ≤ l := by exact_mod_cast j
  have e₁ : (m:ℝ)+l = n := by exact_mod_cast e
  have f₁ : (s:ℝ)+z = d := by exact_mod_cast f
  obtain ⟨r₁,r₂⟩ := abs_le.mp y
  have m₁ := (halfLarge w hc).2.2
  have m₂ := prefixSmall w
  have z₀ := Nat.cast_nonneg (α:=ℝ) z
  have b₀ := Nat.cast_nonneg (α:=ℝ) b
  have x : m+3 ≤ 2*u+halfSample n c := by
    exact_mod_cast (show (m:ℝ)+3 ≤ 2*u+halfSample n c by linarith)
  have x' : 2*u+4 ≤ m+halfSample n c := by
    exact_mod_cast (show 2*(u:ℝ)+4 ≤ m+halfSample n c by linarith)
  unfold adjacentSize
  split <;> omega

theorem localPrice (p : PrefixScale n b c) (ht : R.card ≤ horizon n)
    (X : Space K m 1) (hm : m+R.card=n)
    (hw : avgDefect X (halfSample n c) ≤ totalMean L R (halfSample n c))
    (q : ℕ) (hq : 0 < q) (ha : q+1 ≤ halfSample n c) :
    siteDefect X ∅ q/q ≤ loss L c R ∧ ∀ i, siteDefect X {i} q/q ≤ loss L c R := by
  obtain ⟨M,f⟩ := represent X
  let k := halfSample n c
  obtain ⟨a,d,e,_⟩ := bound p
  have g : totalMean M ∅ k ≤ totalMean L R k := by rw [f.total];exact hw
  have h := totalPos M ∅ k
  obtain ⟨_,_,z,r,_⟩ := repin M ∅ m k q (by simp) hq ha (by unfold k;omega)
  obtain ⟨i,j⟩ := max_le_iff.mp (p.repin m (by omega) (by omega))
  have m₁ : 1/(k:ℝ)*totalMean M ∅ k ≤ loss L c R :=
    mul_le_mul i g h (by unfold costUnit;positivity)
  have m₂ : m/((k:ℝ)*(k-1:ℝ))*totalMean M ∅ k ≤ loss L c R :=
    mul_le_mul j g h (by unfold costUnit;positivity)
  constructor
  · rw [← repinPrice f]
    apply z.trans
    simpa only [one_div,inv_mul_eq_div] using m₁
  intro i
  rw [← repinPrice f]
  apply (r i (by simp)).trans
  rw [div_mul_eq_mul_div] at m₂
  exact m₂

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {v : Cursor K n A.s}

theorem active (laws : P2SliceInterface A) (e : Labels R m) (i : Fin m)
    (hi : e.f i ∉ zeroSites L R) : ∃ x ∈ e.linear A.X, site x i ≠ 0 := by
  obtain ⟨x,hx,g,z⟩ := laws.contract R (e.f i) (e.fresh i)
    (fun a => hi (mem_filter.mpr ⟨mem_compl.mpr (e.fresh i),a⟩))
  have t : x ∈ Tall.clean A.X R := by
    refine ⟨hx,LinearMap.mem_ker.mpr ?_⟩
    funext D
    obtain ⟨j,hj,hv⟩ := (mem_filter.mp D.property).2
    have eq : D.val = ⟨{j},by simp⟩ := Subtype.ext (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr hj) (by rw [card_singleton,D.val.property])).symm
    change x D.val = 0
    rw [eq]
    exact g j hv
  exact ⟨_,⟨x,t,rfl⟩,by rw [e.lineSite];exact z⟩

theorem reach (p : PrefixScale n b c) (a : Regular A R v) (ht : R.card ≤ horizon n) :
    reachable n (prefixLimit n) v.m v.occupation :=
  ⟨v.R.card,A.s,v.hits.card,by rw [a.1];exact ht.trans (bound p).1,
    A.valid.2,card_le_card v.subset,v.remaining,Nat.sub_add_cancel a.2.1⟩

set_option maxHeartbeats 650000 in
theorem single (p : PrefixScale n b c) (w : prefixRoom n b c) (a : Regular A R v)
    (ht : R.card ≤ horizon n) (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j) (i : Fin n) (hi : i ∈ v.Rᶜ) :
    Quad.tau (v.pieces 0) i/v.m.choose v.occupation +
    Quad.tau (v.pieces b) i/v.m.choose (v.occupation+b) ≤
      80*(stake v i+fee L b c v i) := by
  obtain ⟨e⟩ := Labels.make v.R
  have y : i ∈ univ.map e.f := e.onto.symm ▸ hi
  obtain ⟨l,_,rfl⟩ := mem_map.mp y
  obtain ⟨J,g,d⟩ := alg.1 v.m
  let W := e.node a.2.1 a.2.2 J f g b
  have r := reach p a ht
  have hb := p.fixed.1
  obtain ⟨lo,up,_⟩ := a.range p ht
  have step : ParentAndRepinLoss W l (loss L c v.R) := by
    apply localLoss g (alg.2 _ _) (by omega) (by omega)
    intro k u hk hu hu' S hs
    obtain ⟨h₁,h₂⟩ := pinnedSize p w r k u hk hu hu'
    obtain ⟨z,x⟩ := localPrice p (by rw [a.1];exact ht) W.X v.remaining
      (e.average _ (Tiny.physicalRank cols laws) _) _ h₁ h₂
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact z
    exact x l
  have near := p.mix _ _ r 1 le_rfl (by omega)
  have cost := (nodeCosts d W l ⟨le_rfl,by omega⟩ ⟨by omega,by omega⟩
    (lossPos _ _ _) step (a.coeffs p w ht).2 near.2 ⟨near.1,by positivity,le_rfl⟩).2.2.1
  obtain ⟨q₁,q₂⟩ := atNode e a.2.1 a.2.2 J f g b
  have hf : W.fee l (loss L c v.R) ≤ fee L b c v (e.f l) := by
    unfold CommonNode.fee fee W
    rw [q₁,q₁]
    apply add_le_add (le_refl _)
    by_cases he : e.f l ∈ zeroSites L v.R
    · rw [zeroFlag,ite_eq_left he]
      split <;> norm_num
    have nz : activeSite W l := active laws e l he
    rw [zeroFlag,ite_eq_right he,ite_eq_left nz]
  have eq : W.yes l 0-W.no l 0=v.delta (e.f l) 0 := q₂ l
  rw [eq] at cost
  have mix (j : ℕ) : normalizedMix (W.Y j) l =
      Quad.tau (v.pieces j) (e.f l)/v.m.choose (v.occupation+j) := by
    change Quad.tau ((v.pieces j).map (e.read K v.subset
      (by unfold Cursor.occupation;have := a.2.1;omega : v.hits.card+(v.occupation+j)=A.s+j))) l /
        v.m.choose (v.occupation+j) = _
    rw [tau_read e _ _ _ (a.2.2 j).1]
  rw [mix 0,mix b,Nat.add_zero v.occupation] at cost
  unfold stake
  linarith only [cost,hf,le_max_right (-v.delta (e.f l) 0) 0,
    abs_nonneg ((W.yes l b-W.no l b)-v.delta (e.f l) 0)]

def localMix (b : ℕ) (v : Cursor K n s) :=
  (∑ i ∈ v.Rᶜ, Quad.tau (v.pieces b) i)/(v.m*v.m.choose (v.occupation+b):ℝ)

theorem localAvg (p : PrefixScale n b c) (w : prefixRoom n b c) (a : Regular A R v)
    (ht : R.card ≤ horizon n) (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j) :
    localMix 0 v + localMix b v ≤ 80*bill L b c v := by
  have h := avgMono v.Rᶜ (fun i hi => single p w a ht cols laws alg f i hi)
  rw [avgScale,avgAdd,avgAdd] at h
  have r (j : ℕ) : avg v.Rᶜ (fun i => Quad.tau (v.pieces j) i/v.m.choose (v.occupation+j)) =
      localMix j v := by
    unfold avg localMix
    rw [← sum_div,← div_mul_eq_div_div,card_compl,Fintype.card_fin,mul_comm]
    rfl
  rw [← r 0,← r b]
  exact h

theorem firstBudget (p : PrefixScale n b c) (w : prefixRoom n b c)
    (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    {r : History n} {Y : Space K n A.s}
    (hr : r ∈ orders n t) (ht : t ≤ horizon n) (h : FourCaps A Y b c t r) :
    answers A Y r (localMix b) ≤ 1920*power n 1 20*pot A Y b c 0 := by
  have hz (v : Cursor K n A.s) : 0 ≤ localMix 0 v :=
    div_nonneg (sum_nonneg fun _ _ => tau_nonneg _ _) (by positivity)
  refine le_trans (b:=answers A Y r (fun v => 80*bill L b c v))
    (answerMono p laws hr ht (fun v a => (le_add_of_nonneg_left (hz v)).trans
      (localAvg p w a (by rw [(ordered r hr).2.2.1];exact ht) cols laws alg f))) ?_
  rw [expectScale]
  linarith only [h.2.1]

end Perm86.P2.DMix
