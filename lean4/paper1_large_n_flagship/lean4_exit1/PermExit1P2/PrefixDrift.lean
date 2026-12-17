module

public import PermExit1P2.JointPrefix

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s b t : ℕ} {c : ℝ}

namespace Initial

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
    {Y : Space K n A.s} {v : Cursor K n A.s} {R : Flags n} {r : History n}

theorem answerPos (p : PrefixScale n b c) (laws : P2SliceInterface A) (hr : r ∈ orders n t)
    (ht : t ≤ horizon n) {F : Cursor K n A.s → ℝ}
    (h : ∀ v, Regular A r.toFinset v → 0 ≤ F v) : 0 ≤ answers A Y r F :=
  (answerConst (Y:=Y) (A:=A) (r:=r) 0).ge.trans
    (answerMono p laws hr ht (F:=fun _ => 0) h)

theorem payPos (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (Y : Space K n A.s) (ht : t ≤ horizon n) : 0 ≤ pay A Y t :=
  avgNonneg _ (fun _ hr => answerPos p laws hr ht (fun _ _ =>
    avgNonneg _ fun _ _ => le_max_right _ _))

theorem prices (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (Y : Space K n A.s) (ht : t ≤ horizon n) :
    0 ≤ mean A Y t (absGap b) ∧ mean A Y t (absGap b) ≤ mean A Y t (fees L b c) ∧
    mean A Y t (fees L b c) ≤ pot A Y b c t := by
  refine ⟨avgNonneg _ (fun _ hr => answerPos p laws hr ht (fun _ _ => abs_nonneg _)),
    meanMono p laws ht (fun v hv h => ?_),?_⟩
  · have g := h.le.trans ht
    rw [← avgConst (cardRest p g) (absGap b v)]
    exact avgMono _ (fun i _ => (hv.basics p laws g i).2)
  · have f := meanMono (Y:=Y) p laws ht (F:=fees L b c)
      (G:=fun v => gap b v+(2*b+5)*costUnit n c*totalMean L v.R (halfSample n c))
      (fun _ hv h => hv.feeBound p (h.le.trans ht))
    rw [meanAdd,meanScale] at f
    exact f.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (meanTotal p laws Y ht)
      (by unfold costUnit;positivity)))

theorem driftStep (p : PrefixScale n b c) (w : prefixRoom n b c) (laws : P2SliceInterface A)
    (Y : Space K n A.s) (hd : 22*b ≤ p.drift) (ht : t < horizon n) :
    pot A Y b c (t+1) ≤ (1+p.drift/n)*pot A Y b c t-b/(n:ℝ)*pay A Y t := by
  have a := meanMono (Y:=Y) p laws ht.le
    (F:=siteMean (fun v i => branch i (gap b) v))
    (G:=fun v => gap b v+22*b/n*fees L b c v-b/(n:ℝ)*siteMean stake v)
    (fun v hv h => by
      have k := h.le.trans_lt ht
      have g := avgMono v.Rᶜ (f:=fun i => branch i (gap b) v)
        (g:=fun i => v.gap b+(22*b/n)*fee L b c v i-b/(n:ℝ)*stake v i)
        (fun i hi => hv.singleStep p w laws k i (mem_compl.mp hi))
      rw [avgSub,avgAdd,avgScale,avgScale,avgConst (cardRest p k.le)] at g
      exact g)
  rw [← meanStep p laws Y ht.le,meanSub,meanAdd,meanScale,meanScale] at a
  obtain ⟨d,e,f⟩ := prices p laws Y ht.le
  have g := mul_le_mul (div_le_div_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) n)) f
    (d.trans e) (div_nonneg p.discount.1.le (by positivity))
  unfold pot at g ⊢
  unfold pay
  linarith only [a,g]

theorem estimates (p : PrefixScale n b c) (w : prefixRoom n b c) (laws : P2SliceInterface A)
    (Y : Space K n A.s) (hd : 22*b ≤ p.drift) :
    (∀ t ≤ horizon n, 0 ≤ mean A Y t (absGap b) ∧
      mean A Y t (absGap b) ≤ mean A Y t (fees L b c) ∧
      mean A Y t (fees L b c) ≤ 2*pot A Y b c 0) ∧
    ∑ i ∈ Finset.range (horizon n), pay A Y i ≤ 2*n*pot A Y b c 0/b := by
  have h := prefixSum p (by omega) (pot A Y b c) (fun t => mean A Y t (fees L b c))
    (pay A Y) (fun t ht => by
      obtain ⟨d,e,f⟩ := prices p laws Y ht
      exact ⟨d.trans e,f⟩)
    (fun t ht => payPos p laws Y (le_of_lt ht)) (fun t ht => driftStep p w laws Y hd ht)
  exact ⟨fun t ht => ⟨(prices p laws Y ht).1,(prices p laws Y ht).2.1,h.1 t ht⟩,h.2⟩

