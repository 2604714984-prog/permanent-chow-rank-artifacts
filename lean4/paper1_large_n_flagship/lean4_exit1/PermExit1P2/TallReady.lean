module

public import PermExit1P2.TallHull

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex (cols matchesRank)
variable {Z : Space K n d} {X : Space K n 1} {J : Space K n 2}
    {a : HighScale src n b c d}

structure Ready (a : HighScale src n b c d) (L : Parent K n) (Z : Space K n d)
    (X : Space K n 1) (J : Space K n 2) (R H U : Flags n) : Prop where
  eq : U = Rᶜ \ H
  time : afterCut n R.card H.card U.card a.constants.CH
  positive : 0 < (U.card:ℝ)
  dense : (etaZ:ℝ)*n^d ≤ dim Z
  nested : Quad.Nested L J
  columns : matchesRank L X
  linear : ∀ S ⊆ U, c/8*S.card ≤ dim (cols (clean X R) S)

theorem rate (a : HighScale src n b c d) : 0 < c ∧ c ≤ 1 := by
  rcases a.prefix.fixed.2 with e|e <;> constructor <;> linarith [samHalfRange.1,samQuarter]

theorem fewLow (l : ℝ) (hl : 0 < l)
    (s : 0 ≤ ∑ i ∈ U, ξ i) (z : ∑ i ∈ U, max (ξ i) 0 = (U.card:ℝ)) :
    ((Quad.low U ξ l).card:ℝ) ≤ U.card/l := by
  have h : ∑ i ∈ U, (if ξ i < -l then l else 0) ≤ ∑ i ∈ U, (max (ξ i) 0-ξ i) := by
    apply sum_le_sum
    intro i _
    split <;> linarith [le_max_right (ξ i) 0,le_max_left (ξ i) 0]
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_sub_distrib,z] at h
  exact (le_div_iff₀ hl).mpr (h.trans (sub_le_self _ s))

theorem Ready.wide (r : Ready a L Z X J R H U) {S : Flags n} (h : S ⊆ U) :
    c*S.card/8 ≤ dim (slotSpan L S) := by
  let f := (inclusion (show clean X R ≤ X from inf_le_left)).dualMap
  have eq : (cols X S).map f = cols (clean X R) S := by
    rw [cols,map_span,Set.image_image];rfl
  rw [r.columns]
  have g := r.linear S h
  rw [← eq] at g
  exact le_trans (by linarith only [g] : c*S.card/8 ≤ dim ((cols X S).map f))
    (by unfold dim;exact_mod_cast Submodule.finrank_map_le _ _)

theorem Ready.odd (r : Ready a L Z X J R H U) {B : Flags n}
    (few : (B.card:ℝ) ≤ U.card/(a.constants.cut:ℝ))
    (lo : ∀ i ∈ U \ B, -(a.constants.cut:ℝ) ≤ ξ i) :
    supply (clean Z R) (U \ B) ξ (d*(-(a.constants.cut:ℝ))) (degreeD b d a.constants.k)
      ((etaZ:ℝ)/2*U.card^d) := by
  apply oddSupply Z lo r.eq _ r.dense (by exact_mod_cast src.rationalZ.1)
  apply le_trans _ (a.odd.2 _ _ _ r.time).2
  gcongr

def threshold (a : HighScale src n b c d) := (degreeD b d a.constants.k:ℝ)*a.constants.cut

theorem thresholdBig (a : HighScale src n b c d) : 1 ≤ threshold a := by
  have d : 1 ≤ degreeD b d a.constants.k := by unfold degreeD;omega
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast d) (by exact_mod_cast a.order.1)

theorem Ready.quad (r : Ready a L Z X J R H U) {S G : Flags n} (s : S ⊆ G) (g : G ⊆ U)
    (big : U.card/(16*threshold a) ≤ (S.card:ℝ)) {x : ℝ} (lo : ∀ i ∈ S, x ≤ ξ i) :
    let D := degreeD b d a.constants.k
    supply (clean J R) G ξ (2*x) D
      (c^2/(512*(4*(4*(D:ℝ)*a.constants.cut))^2)*U.card^2) := by
  intro D
  have e : 4*(4*(D:ℝ)*a.constants.cut) = 16*threshold a := by unfold threshold D;ring
  apply quadSupply r.nested s g lo (rate a).1 (r.wide (s.trans g))
  have h := a.internal _ _ _ r.time S.card
    ⟨by rw [e];exact big,by exact_mod_cast card_le_card (s.trans g)⟩
  apply le_trans _ h
  rw [e]
  have p : 0 < threshold a := lt_of_lt_of_le (by norm_num) (thresholdBig a)
  exact le_trans (le_of_eq (by field_simp : c^2/(512*(16*threshold a)^2)*U.card^2 =
    c^2*(U.card/(16*threshold a))^2/512)) (by gcongr)

theorem cutLarge (a : HighScale src n b c d) : 2 ≤ (a.constants.cut:ℝ) := by
  have h := (lt_min_iff.mp a.order.2.1).2
  have p : (0:ℝ) < a.constants.cut := by exact_mod_cast a.order.1
  have e : 1/(a.constants.cut:ℝ) < 1/2 := by
    nlinarith [(rate a).1,(rate a).2]
  linarith [(div_lt_iff₀ p).mp e]

theorem many {B : Flags n} (a : HighScale src n b c d) (few : (B.card:ℝ) ≤ U.card/(a.constants.cut:ℝ)) :
    (U.card:ℝ)/2 ≤ (U \ B).card ∧ U.card/(16*threshold a) ≤ ((U \ B).card:ℝ) := by
  have u : U.card/(a.constants.cut:ℝ) ≤ U.card/(2:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (cutLarge a)
  have e : (U.card:ℝ) ≤ (U \ B).card+(B.card:ℝ) := by
    exact_mod_cast (show U.card ≤ (U \ B).card+B.card by
      have := card_sdiff_add_card_inter U B
      have := card_le_card (inter_subset_right (s₁:=U) (s₂:=B))
      omega)
  have k : (U.card:ℝ)/2 ≤ (U \ B).card := by linarith
  exact ⟨k,le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (show 2 ≤ 16*threshold a by linarith [thresholdBig a])) k⟩
