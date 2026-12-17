module

public import PermExit1P2.DOutGain

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical

universe u
variable {K : Type u} [Field K] {n s : ℕ} {L : Parent K n} {src : P2NumericInterface}

open Starting Quad

def debit (v : Cursor K n s) (H : Flags n) := max (loss v H) 0

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {z : EndPlan src} {a : QuadScale n z}
    {η : Flags n} {t : ℕ} {tree : ReadTree A B a.sel.tree.config}
    {v : Cursor K n A.s}

theorem positiveAverage (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    (good : Good a.sel.tree L tree.openSites η) (ht : t ≤ a.T)
    (long : TableLaw tree a.sel.tree.longFine)
    (F : Flags n → Flags n)
    (hh : ∀ W ∈ (univ : Flags n).powersetCard A.s,
      F W ⊆ ((tree.flow η).follow W t).Rᶜ ∧ (F W).card ≤ a.hMax) :
    let w := tree.flow η
    fixedMean univ (fun W => debit (w.follow W t) (F W)) A.s ≤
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
    have j' : debit (w.follow W t) (F W) ≤ _ := max_le j
      (add_nonneg y.2 (mul_nonneg y.1 (sum_nonneg fun i _ =>
        add_nonneg (mul_nonneg (by positivity) (le_max_right _ _))
          (mul_nonneg (by norm_num) sh))))
    refine j'.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (cash (a:=a) _ k sh) y.1)).trans_eq ?_)
    unfold C P G d b
    ring
  rw [fixedAffine (by have := A.valid.1;omega)]
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left u z₀)) le_rfl) (le_of_eq ?_)
  change slope a*unitCost z*subsetMean w t F+C*((2*a.sel.tree.longFine.caps.K+2*(↑b:ℝ)+4)/n)+
    (offset a+C*d)=_
  unfold allowance C d b
  push_cast
  ring

theorem byCursor (a : QuadScale n z) (tree : ReadTree A B a.sel.tree.config)
    (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Rings K) (f : ∀ j, Tiny.coefficients I j)
    (three : TableLaw tree a.sel.tree.threeFine) (long : TableLaw tree a.sel.tree.longFine)
    (good : Good a.sel.tree L tree.openSites η) (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (score : tree.costAt t η ≤ z.base.caps.read*z.span.excess+a.sel.tree.selectionError) :
    let k := atTime a t
    let w := tree.flow η
    ∀ F : Cursor K n A.s → Flags n, (∀ v, w.reached k v → Leaf (a:=a) tree η k v (F v)) →
      fixedMean univ (fun W => debit (w.follow W k) (F (w.follow W k))) A.s ≤
        allowance a (tree.skipTotal t η+setEnvelope z (sizeRate z) n) := by
  intro k w
  have hu : k ≤ a.T := Nat.add_le_add_left (mem_Ico.mp ht).2.le _
  intro H hH
  let F := fun W => H (w.follow W k)
  have hF := fun W => hH _ (w.followReached W k)
  have p := cThreePos z
  have ok : LeafSets w k (sizeRate z) F := by
    intro W _
    refine ⟨(hF W).1,?_⟩
    have tm := (w.reachedTime (by simp [w,ReadTree.flow,ReadTree.root]) (w.followReached W k)).2
    have e : ((w.follow W k).R.card:ℝ) ≤ k := by exact_mod_cast (show _ ≤ k from (Nat.le_add_right _ _).trans tm)
    rw [sizeRate,div_mul_eq_mul_div,le_div_iff₀ p]
    linarith only [e,(hF W).2.1]
  have h := setsBound a.sel tree three laws good ht score (by unfold sizeRate;positivity : 0 < sizeRate z)
  have y : subsetMean w k F ≤ tree.skipTotal t η+setEnvelope z (sizeRate z) n :=
    (h.2 F ok).trans (add_le_add le_rfl h.1.2)
  refine (positiveAverage cols laws alg f good hu long F
    (fun W _ => ⟨(hF W).1,(hF W).2.2.1⟩)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left y (by unfold unitCost;positivity)) le_rfl) (priceNonneg a).1)
