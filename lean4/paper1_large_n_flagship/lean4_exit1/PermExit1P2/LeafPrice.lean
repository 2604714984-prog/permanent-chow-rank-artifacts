module

public import PermExit1P2.LeafTangent
public import PermExit1P2.SetLimit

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

theorem fixedAffine (hs : s ≤ n) (F G : Flags n → ℝ) (x y z : ℝ) :
    fixedMean univ (fun W => x*F W+y*G W+z) s =
      x*fixedMean univ F s+y*fixedMean univ G s+z := by
  have t : fixedMean (univ : Flags n) (fun _ => z) s=z :=
    fixedUnit _ s (by simpa) z
  conv_rhs => rhs;rw [← t]
  simp only [fixedMean,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]

def loss (v : Cursor K n s) (H : Flags n) := v.level 0-adjusted v H

def unitCost (z : EndPlan src) := 1+3/(z.span.L:ℝ)

def allowance {z : EndPlan src} (a : QuadScale n z) (S : ℝ) :=
  let b : ℝ := z.span.L+3
  offset a+slope a*(unitCost z*S+60*a.hMax*((2*a.sel.tree.longFine.caps.K+2*b+4)/n+(2*b+4)/n))

theorem cash {z : EndPlan src} {a : QuadScale n z} (v : Cursor K n s)
    (hc : H.card ≤ a.hMax) (sh : 0 ≤ v.shifted (z.span.L+3)) :
    ∑ i ∈ H, amount z v i ≤ unitCost z*(∑ i ∈ H, stake v i)+
      60*a.hMax*(|v.gap (z.span.L+3)|+(2*(↑(z.span.L+3:ℕ):ℝ)+4)/n) := by
  unfold amount unitCost
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_left_comm (H.card:ℝ),← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num))
    (add_le_add (le_abs_self _) le_rfl) sh (by positivity))

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {v : Cursor K n A.s}
    {z : EndPlan src} {a : QuadScale n z} {η : Flags n} {t : ℕ}
    {tree : ReadTree A B a.sel.tree.config}

theorem averaged (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    (good : Good a.sel.tree L tree.openSites η) (ht : t ≤ a.T)
    (long : TableLaw tree a.sel.tree.longFine)
    (F : Flags n → Flags n)
    (hh : ∀ W ∈ (univ : Flags n).powersetCard A.s,
      F W ⊆ ((tree.flow η).follow W t).Rᶜ ∧ (F W).card ≤ a.hMax) :
    let w := tree.flow η
    fixedMean univ (fun W => loss (w.follow W t) (F W)) A.s ≤
      allowance a (subsetMean w t F) := by
  intro w
  let b := z.span.L+3
  let G := fun W => |(w.follow W t).gap b|
  let P := fun W => ∑ i ∈ F W, stake (w.follow W t) i
  let C := slope a*60*a.hMax
  let d := (2*(b:ℝ)+4)/n
  have y := priceNonneg a
  have z₀ : 0 ≤ C := by unfold C;exact mul_nonneg (mul_nonneg y.1 (by norm_num)) (by positivity)
  obtain ⟨l,u,_⟩ := long η t ht
  refine le_trans (b:=fixedMean univ
    (fun W => (slope a*unitCost z)*P W+C*G W+(offset a+C*d)) A.s) (fixedOrder _ _ ?_) ?_
  · intro W hW
    obtain ⟨h,k⟩ := hh W hW
    have hv := w.followReached W t
    have sh : 0 ≤ (w.follow W t).shifted b := by
      unfold Cursor.shifted
      exact le_trans a.sel.tree.caps.2.1 (add_le_add (l _ hv) le_rfl)
    have j := price cols laws alg f hv ht good h k sh
    refine j.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (cash (a:=a) _ k sh) y.1)).trans_eq ?_)
    unfold C P G d b
    ring
  rw [fixedAffine (by have := A.valid.1;omega)]
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left u z₀)) le_rfl) (le_of_eq ?_)
  change slope a*unitCost z*subsetMean w t F+C*((2*a.sel.tree.longFine.caps.K+2*(↑b:ℝ)+4)/n)+
    (offset a+C*d)=_
  unfold allowance C d b
  push_cast
  ring
