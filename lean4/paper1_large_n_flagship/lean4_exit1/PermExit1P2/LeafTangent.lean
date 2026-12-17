module

public import PermExit1P2.LeafCentered
public import PermExit1P2.Tangent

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

def adjusted (v : Cursor K n s) (H : Flags n) :=
  ∑ k ∈ range (timeEnd n), weight H (v.pieces 0) (v.m.choose v.occupation) k*
    patternRatio v.m v.occupation H.card (size H k)

def slope {z : EndPlan src} (a : QuadScale n z) :=
  (2+a.C_quad*(1+(a.T:ℝ))/n)/n

def offset {z : EndPlan src} (a : QuadScale n z) := a.C_quad*a.hMax/(n:ℝ)^2

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {v : Cursor K n A.s}
    {z : EndPlan src} {a : QuadScale n z} {η : Flags n} {t : ℕ}
    {tree : ReadTree A B a.sel.tree.config}

theorem priceNonneg (a : QuadScale n z) : 0 ≤ slope a ∧ 0 ≤ offset a := by
  have := a.tangent.1
  unfold slope offset
  constructor <;> positivity

theorem room (hv : (tree.flow η).reached t v) (ht : t ≤ a.T) :
    reachable n a.T v.m v.occupation ∧ v.hits.card ≤ A.s := by
  obtain ⟨_,hh⟩ := (tree.flow η).reachedTime (by simp [ReadTree.flow,ReadTree.root]) hv
  have hl : v.R.card ≤ a.T := by omega
  have hz := (a.sel.tree.reserveSpan A.valid.2 hl (card_le_card v.subset) (b:=3) (by omega)).2.2.1
  exact ⟨⟨v.R.card,A.s,v.hits.card,hl,A.valid.2,card_le_card v.subset,v.remaining,
    Nat.sub_add_cancel hz.le⟩,hz.le⟩

theorem price (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    (hv : (tree.flow η).reached t v) (ht : t ≤ a.T)
    (good : Good a.sel.tree L tree.openSites η)
    (hs : H ⊆ v.Rᶜ) (hc : H.card ≤ a.hMax) (sh : 0 ≤ v.shifted (z.span.L+3)) :
    v.level 0-adjusted v H ≤ offset a+slope a*(∑ i ∈ H, amount z v i) := by
  obtain ⟨r,h⟩ := room hv ht
  obtain ⟨lo,up,_⟩ := a.room _ _ r
  change a.hMax+2 ≤ v.occupation at lo
  change a.hMax+2+v.occupation ≤ v.m at up
  have hp := a.tangent.1
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  let θ := (v.occupation:ℝ)/v.m
  have hθ : θ ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold θ;positivity,
    div_le_one_of_le₀ (by exact_mod_cast (show v.occupation ≤ v.m by omega)) (by positivity)⟩
  let D : ℝ := v.m.choose v.occupation
  have hd : 0 < D := by unfold D;exact_mod_cast Nat.choose_pos (show v.occupation ≤ v.m by omega)
  have unit : ∑ k ∈ range (timeEnd n), weight H (v.pieces 0) D k ≤ 1 := by
    rw [sumWeight,div_le_one hd]
    exact supportCap (tree.common laws η hv 0).1
  obtain ⟨b,c⟩ := a.tangent.2 _ _ r H.card hc
  have g := tangentLoss (by omega : H.card+2 ≤ v.occupation) (by omega : H.card+2+v.occupation ≤ v.m)
    _ _ (fun i _ => sizeRange H i) (weight H (v.pieces 0) D)
    (by intros;unfold weight dim;positivity) unit hθ (by positivity) b
    (centeredLeaf cols laws alg f hv ht good r h hs)
  rw [sumWeight] at g
  refine g.trans (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hp.le) (by positivity)) ?_)
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i _ => add_nonneg
    (mul_nonneg (by positivity) (le_max_right _ _)) (mul_nonneg (by norm_num) sh))
  unfold slope
  rw [le_div_iff₀ hn]
  unfold QuadScale.T θ
  linarith only [(abs_le.mp c).2]
