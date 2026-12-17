module

public import PermExit1P2.TallReady

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

variable {Z : Space K n d} {X : Space K n 1} {J : Space K n 2}
    {a : HighScale src n b c d}

theorem paid (a : HighScale src n b c d) (N : ℕ) (h : 0 < (N:ℝ)) :
    a.constants.γ*(N:ℝ)^(size b d a.constants.k-1)*N <
    price b d a.constants.k c a.constants.cut N*(N:ℝ)/4 := by
  have v : a.constants.γ < c*fuel b d a.constants.k c a.constants.cut/64 :=
    a.margin.2.1.trans_le a.margin.2.2
  rw [sizeEq,price]
  have p := mul_lt_mul_of_pos_right v
    (by positivity : 0 < (N:ℝ)^(degreeD b d a.constants.k-1)*N)
  have g := a.margin.1
  linarith only [p,show 0 < a.constants.γ*((N:ℝ)^(degreeD b d a.constants.k-1)*N) by positivity]

theorem heavyRoom (a : HighScale src n b c d) (t : ℝ) :
    t < max (4*threshold a) (2*t)+(↑(b+1:ℕ):ℝ)*(d*(-(a.constants.cut:ℝ)))+
      a.constants.k*(2*(-(a.constants.cut:ℝ))) := by
  have l := thresholdBig a
  have h : (↑(b+1:ℕ):ℝ)*(d*(-(a.constants.cut:ℝ)))+
      a.constants.k*(2*(-(a.constants.cut:ℝ))) = -threshold a+a.constants.cut := by
    unfold threshold degreeD;push_cast;ring
  linarith only [l,h,le_max_left (4*threshold a) (2*t),le_max_right (4*threshold a) (2*t),
    Nat.cast_nonneg (α:=ℝ) a.constants.cut]

theorem middleRoom (a : HighScale src n b c d) :
    1 < -(a.constants.cut:ℝ)+(↑(b+1:ℕ):ℝ)*(d*(-(a.constants.cut:ℝ)))+
      a.constants.k*(2*(1/4:ℝ)) := by
  push_cast
  linarith only [highWeightScale a]

theorem weigh {I : Finset (Word n d)} (pos : ∀ A ∈ I, 0 < wt ξ A) :
    ((I.filter fun A => 1 < wt ξ A).card:ℝ) ≤ ∑ A ∈ I, wt ξ A := by
  have m : (∑ _A ∈ I.filter (fun A => 1 < wt ξ A), (1:ℝ)) ≤ ∑ A ∈ I, wt ξ A :=
    (sum_le_sum fun A hA => (mem_filter.mp hA).2.le).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A hA _ => (pos A hA).le)
  simpa using m

variable [CharZero K] {I : P2BridgeInterface K n}

set_option maxHeartbeats 800000 in
theorem Ready.interior (r : Ready a L Z X J R H U) (law : Product I) :
    target (retain (block I b a.constants.k (clean Z R) (clean X R) (clean J R)) U)
      U a.constants.γ := by
  apply interiorByWeight a.margin.1 _ r.positive
  intro η s z
  let l := (a.constants.cut:ℝ)
  let B := Quad.low U η l
  let G := U \ B
  let W := block I b a.constants.k (clean Z R) (clean X R) (clean J R)
  let P := price b d a.constants.k c a.constants.cut U.card
  let T := good W G η
  have tg := goodCols (show G ⊆ U from sdiff_subset) η W
  refine ⟨T,tg.1,tg.2,lt_of_lt_of_le (paid a _ r.positive) ?_⟩
  have ep : 0 < (etaZ:ℝ) := by exact_mod_cast src.rationalZ.1
  have p : 0 ≤ P := by
    have := (rate a).1
    unfold P price fuel
    positivity
  have hl : 0 < l := by unfold l;linarith [cutLarge a]
  have h := fewLow l hl s z
  have lo : ∀ i ∈ G, -l ≤ η i := by
    intro i hi
    obtain ⟨q,k⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun v => k (mem_filter.mpr ⟨q,v⟩)
  have v := r.odd h lo
  have m := many a h
  have pos : ∀ A ∈ T, 0 < wt η A := fun _ ha => (mem_filter.mp ha).2
  have ht := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (thresholdBig a)
  rcases Quad.sizeAlternative (threshold a) ht z with e|e
  · let S := Quad.heavy U η (threshold a)
    have j := r.quad (Subset.refl G) sdiff_subset m.2 lo
    have bc : ∀ t ≥ (0:ℝ), P*(S.filter (fun i => t ≤ η i/2)).card ≤
        ((T.filter fun A => t < wt η A).card:ℝ) := by
      intro t pt
      let F := S.filter fun i => t ≤ η i/2
      have f : F ⊆ G := by
        intro i hi
        obtain ⟨u,w⟩ := mem_filter.mp (mem_filter.mp hi).1
        exact mem_sdiff.mpr ⟨u,fun k => by linarith [(mem_filter.mp k).2]⟩
      have g : ∀ i ∈ F, max (4*threshold a) (2*t) ≤ η i := by
        intro i hi
        obtain ⟨u,w⟩ := mem_filter.mp hi
        exact max_le (mem_filter.mp u).2.le (by linarith)
      exact grow law _ ep v j (single _ f g (r.linear F (f.trans sdiff_subset))) (heavyRoom a t) pt
    have y := Quad.tailCompare S T (fun i => η i/2) (wt η) P 0 le_rfl
      (fun i hi => by linarith [(mem_filter.mp hi).2]) bc
    have f : ∑ A ∈ T, max (wt η A) 0 = ∑ A ∈ T, wt η A :=
      sum_congr rfl fun A ha => max_eq_left (pos A ha).le
    have ys : ∑ i ∈ S, η i/2 = (∑ i ∈ S, η i)/2 := by simp only [div_eq_mul_inv,sum_mul]
    simp only [sub_zero,f,ys] at y
    change P*U.card/4 ≤ _
    change (U.card:ℝ)/2 ≤ ∑ i ∈ S, η i at e
    linarith only [y,mul_le_mul_of_nonneg_left e p]
  let S := Quad.middle U η (threshold a)
  have f : S ⊆ G := by
    intro i hi
    obtain ⟨u,w,_⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨u,fun k => by linarith [(mem_filter.mp k).2]⟩
  have j := r.quad f sdiff_subset e (x:=1/4) (fun _ hi => (mem_filter.mp hi).2.1)
  have g := grow law _ ep v j (single _ (Subset.refl G) lo (r.linear G sdiff_subset))
    (middleRoom a) (by norm_num)
  apply le_trans _ (g.trans (weigh pos))
  change P*U.card/4 ≤ P*G.card
  linarith only [mul_le_mul_of_nonneg_left m.1 p,mul_nonneg p (Nat.cast_nonneg (α:=ℝ) U.card)]
