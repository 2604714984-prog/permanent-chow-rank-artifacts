module

public import PermExit1P2.OrderFee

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

def mean (A : LocalInput I L n2) (Y : Space K n A.s) (t : ℕ) (F : Cursor K n A.s → ℝ) :=
  avg (orders n t) (fun r => answers A Y r F)

def siteMean (F : Cursor K n s → Fin n → ℝ) (v : Cursor K n s) := avg v.Rᶜ (F v)

def gap (b : ℕ) (v : Cursor K n s) := v.gap b

def absGap (b : ℕ) (v : Cursor K n s) := |v.gap b|

def fees (L : Parent K n) (b : ℕ) (c : ℝ) (v : Cursor K n s) := siteMean (fee L b c) v

def bill (L : Parent K n) (b : ℕ) (c : ℝ) (v : Cursor K n s) := siteMean stake v+fees L b c v

def w₀ (L : Parent K n) (c : ℝ) := totalMean L ∅ ⌊c*n⌋₊

def shift (L : Parent K n) (b : ℕ) (c : ℝ) := (2*b+5)*costUnit n c*w₀ L c

def pot (A : LocalInput I L n2) (Y : Space K n A.s) (b : ℕ) (c : ℝ) (t : ℕ) :=
  mean A Y t (gap b) + shift L b c

def pay (A : LocalInput I L n2) (Y : Space K n A.s) (t : ℕ) := mean A Y t (siteMean stake)

theorem cardRest (p : PrefixScale n b c) (h : R.card ≤ horizon n) : Rᶜ.Nonempty := by
  obtain ⟨a,d,e,f⟩ := bound p
  rw [← card_pos,card_compl,Fintype.card_fin]
  omega

theorem meanMono (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (ht : t ≤ horizon n) {F G : Cursor K n A.s → ℝ}
    (h : ∀ v, Regular A v.R v → v.R.card=t → F v ≤ G v) :
    mean A Y t F ≤ mean A Y t G := by
  refine avgMono _ fun r hr => answerMono p laws hr ht (fun v hv => ?_)
  exact h v (by rw [hv.1];exact hv) (hv.1 ▸ (ordered r hr).2.2.1)

theorem meanAdd (A : LocalInput I L n2) (Y : Space K n A.s)
    (t : ℕ) (F G : Cursor K n A.s → ℝ) :
    mean A Y t (fun v => F v+G v) = mean A Y t F+mean A Y t G := by
  simp only [mean,expectAdd,avgAdd]

theorem meanSub (A : LocalInput I L n2) (Y : Space K n A.s)
    (t : ℕ) (F G : Cursor K n A.s → ℝ) :
    mean A Y t (fun v => F v-G v) = mean A Y t F-mean A Y t G := by
  simp only [mean,expectSub,avgSub]

theorem meanScale (A : LocalInput I L n2) (Y : Space K n A.s)
    (t : ℕ) (x : ℝ) (F : Cursor K n A.s → ℝ) :
    mean A Y t (fun v => x*F v) = x*mean A Y t F := by
  simp only [mean,expectScale,avgScale]

theorem meanStep (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (Y : Space K n A.s) (ht : t ≤ horizon n) (F : Cursor K n A.s → ℝ) :
    mean A Y (t+1) F = mean A Y t (siteMean fun v i => branch i F v) := by
  rw [mean,orderStep,mean]
  apply avgEq
  intro r hr
  simp only [answerStep]
  rw [expectAvg (answers A Y r) (rest r) (fun v i => branch i F v)]
  apply le_antisymm <;> apply answerMono p laws hr ht <;>
    intro v hv <;> simp only [siteMean,hv.1,rest] <;> exact le_rfl

theorem meanTotal (p : PrefixScale n b c) (laws : P2SliceInterface A) (Y : Space K n A.s)
    (ht : t ≤ horizon n) : mean A Y t (fun v => totalMean L v.R (halfSample n c)) ≤ w₀ L c := by
  obtain ⟨a,d,e,f⟩ := bound p
  apply le_trans _ (totalMono L ∅ (k:=t+halfSample n c) (j:=⌊c*n⌋₊)
    (by omega) (by omega) (by simpa using e))
  rw [← totalOrder L t _ (by omega)]
  refine avgMono _ fun r hr => ?_
  rw [← answerConst (A:=A) (Y:=Y) (r:=r) (totalMean L r.toFinset _)]
  apply answerMono p laws hr ht
  intro v hv
  rw [hv.1]

theorem Regular.feeBound (_a : Regular A v.R v) (p : PrefixScale n b c)
    (ht : v.R.card ≤ horizon n) :
    fees L b c v ≤ v.gap b + (2*b+5)*costUnit n c*totalMean L v.R (halfSample n c) := by
  have u := (repinned L p ht (q:=1) (by decide) (bound p).2.2.2).2.2
  have e : avg v.Rᶜ (zeroFlag L v.R) = (zeroSites L v.R).card/(v.Rᶜ.card:ℝ) := by
    classical
    rw [avg]
    simp only [zeroFlag,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show zeroSites L v.R ⊆ v.Rᶜ from filter_subset _ _),sum_const,nsmul_eq_mul,mul_one]
  unfold fees siteMean fee
  rw [avgAdd,avgConst (cardRest p ht),e]
  unfold loss at *
  linarith only [u]

