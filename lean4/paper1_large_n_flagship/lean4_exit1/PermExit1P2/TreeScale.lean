module

public import PermExit1P2.Moments

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

variable {src : P2NumericInterface}

structure QuadraticCaps where
  c₃ : ℝ
  cut : ℝ
  γ : ℝ
  trace : ℝ
  cost : ℝ

structure SpanChoice where
  L : ℕ
  rate : ℝ
  ζ : ℝ

def SpanChoice.excess (v : SpanChoice) := (1+3/(v.L:ℝ))*(1-v.rate)/v.rate-1

structure EndPlan (src : P2NumericInterface) where
  base : ThreeStepPlan src
  quadratic : QuadraticCaps
  interior : let c := sam/2
             quadratic.c₃ = c^2/16 ∧ 8/quadratic.c₃ < quadratic.cut ∧
             0 < quadratic.γ ∧ quadratic.γ < min (quadratic.c₃/32) (c^2/(256*(16*quadratic.cut)^2))
  trace : quadratic.trace = (src.tracePair 2 (quadratic.γ/2) 16 4).1 ∧
    8*quadratic.trace ≤ quadratic.cost ∧ 0 < quadratic.trace
  span : SpanChoice
  order : 1 ≤ span.L ∧ 1/3 < span.rate ∧ span.rate < 1/2 ∧ 0 < span.ζ ∧ span.ζ ≤ 1
  loss : base.caps.read*span.excess+quadratic.cost*√span.ζ < base.caps.bias/3

def EndPlan.traceStart (e : EndPlan src) := (src.tracePair 2 (e.quadratic.γ/2) 16 4).2

structure OpeningData where
  T : ℕ
  ξ : ℝ
  C : ℝ
  cap : ℝ

structure OpeningScale (n : ℕ) (e : EndPlan src) where
  data : OpeningData
  constants : max (2*e.base.caps.K+10) e.base.caps.read ≤ data.cap
  gap : FourScale src n (sam/2) data.ξ data.C
  length : 1 ≤ data.T ∧ data.T+1 ≤ ⌊sam*n/2⌋₊ ∧
    0 < data.ξ ∧ data.ξ < e.span.ζ/4 ∧ data.cap/data.C < e.span.ζ/4 ∧
    data.cap/(data.T*gap.constants.gap) < e.span.ζ/4
  force : ∀ h ≤ data.T+1, (sam/2)^h*n.choose h ≤ (Nat.choose ⌊sam*n⌋₊ h:ℝ) ∧
    (2/sam)^h*(n:ℝ)^(-100:ℤ) ≤ sam^2/1024
  room : 4*power n 3 4+10+data.T ≤ sam*((n:ℝ)-data.T)/64

structure RaisedRates where
  rate : ℝ
  ρ : ℝ

def RaisedRates.stop (r : RaisedRates) := r.ρ^2/100
def RaisedRates.reserve (r : RaisedRates) (n : ℕ) := ⌊r.ρ*n/3⌋₊
def trialLimit (n : ℕ) := ⌊power n 17 20⌋₊

def MomentScale.drift {n b} (m : MomentScale src n b) := (m.high 3 (Or.inl rfl)).prefix.drift

theorem MomentScale.driftBound {n b} (m : MomentScale src n b) :
    22*(b:ℝ) ≤ m.drift ∧ m.drift = (m.high 5 (Or.inr rfl)).prefix.drift := by
  obtain ⟨x,y,h⟩ := m.same
  unfold drift
  rw [h 3 (Or.inl rfl), h 5 (Or.inr rfl)]
  exact ⟨(driftStar_bounds _ _ _).1, rfl⟩

def BudgetCaps {n b} (m : MomentScale src n b) :=
  -(b:ℝ)/n+(2*(b:ℝ)+4)/n ≥ 0 ∧ 2*(b:ℝ)+4 ≤ m.caps.K ∧ (2*m.caps.K+2*b+4)/n > 0

def Discount {n b} (m : MomentScale src n b) (T : ℕ) :=
  1/2 ≤ ((1+m.drift/n)^T)⁻¹

theorem Discount.of_log {n b} (m : MomentScale src n b) (T : ℕ)
    (ht : T*m.drift/n ≤ log 2) : Discount m T :=
  discountHalf T (by exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide) m.tiny.subboard.1))
    (le_trans (by positivity) m.driftBound.1) ht

structure TreeScale (n : ℕ) (e : EndPlan src) where
  opening : OpeningScale n e
  long : FixedDegreePlan src (e.span.L+3) (by omega)
  rates : RaisedRates
  order : let x := e.span.rate
          1/3 < x ∧ x < x+(1-x)*rates.ρ ∧ x+(1-x)*rates.ρ < rates.rate ∧
          rates.rate < 1/2 ∧ 0 < rates.ρ ∧ rates.stop < rates.ρ
  raised : SampleScale n rates.rate
  time : 2*(opening.data.T+trialLimit n) < n ∧ max e.base.N long.N ≤ n
  reserve : let k := rates.reserve n
            let T := opening.data.T+trialLimit n
            1 < k ∧ rates.ρ*n/4 ≤ (k:ℝ)-1 ∧
            8*power n 3 4+24+T+2*((e.span.L:ℝ)+3) < (k:ℝ)-1 ∧
            1/2 ≤ binEvent (n-T) rates.ρ (k ≤ ·)
  repin : ∀ U ∈ Set.Icc 0 rates.stop,
    let k : ℝ := rates.reserve n
    2*U/k ≤ 8*U/(rates.ρ*(k-1)) ∧ 8*U/(rates.ρ*(k-1)) ≤ 32*U/(rates.ρ^2*n) ∧
      32*U/(rates.ρ^2*n) ≤ 8/(25*(n:ℝ))
  discount : let T := opening.data.T+trialLimit n
             Discount (e.base.three.fine n (e.base.large.trans (le_max_left _ _ |>.trans time.2))) T ∧
             Discount (long.fine n (le_max_right _ _ |>.trans time.2)) T
  caps : BudgetCaps (e.base.three.fine n (e.base.large.trans (le_max_left _ _ |>.trans time.2))) ∧
    BudgetCaps (long.fine n (le_max_right _ _ |>.trans time.2))

variable {n : ℕ} {e : EndPlan src}

def TreeScale.T (r : TreeScale n e) := r.opening.data.T+trialLimit n
def TreeScale.threeFine (r : TreeScale n e) :=
  e.base.three.fine n (e.base.large.trans (le_max_left _ _ |>.trans r.time.2))
def TreeScale.longFine (r : TreeScale n e) := r.long.fine n (le_max_right _ _ |>.trans r.time.2)

theorem TreeScale.readCost (r : TreeScale n e) :
    2*r.threeFine.caps.K/3 = e.base.caps.read := by
  rw [e.base.read.1, e.base.root.1]
  unfold threeFine
  rw [(e.base.three.uniform n e.base.three.N _ le_rfl).1]

def firstTrial (n : ℕ) := ⌈power n 4 5⌉₊
def TreeScale.bad (r : TreeScale n e) :=
  r.raised.error * (r.rates.rate^(2^r.opening.data.T-1:ℕ))⁻¹ / r.rates.stop

def TreeScale.selectionError (r : TreeScale n e) :=
  let C := e.base.caps.read
  (40*C/(e.span.rate*√(log n))+C*(1+e.span.excess)*r.bad)/(1-r.bad)

structure SelectScale (n : ℕ) (e : EndPlan src) where
  tree : TreeScale n e
  interval : 1 ≤ firstTrial n ∧ firstTrial n < trialLimit n ∧
    log n/40 ≤ ∑ i ∈ Ico (firstTrial n) (trialLimit n), 1/(i:ℝ) ∧ 0 < log n/40
  mass : 0 ≤ tree.bad ∧ tree.bad < 1/2
  score : 0 ≤ e.span.excess
  subsetCap : ∀ t ∈ Ico (firstTrial n) (trialLimit n),
    ((tree.opening.data.T:ℝ)+t)/t ≤ 2 ∧ 0 ≤ tree.selectionError ∧
    0 < (t:ℝ)/n ∧ (t:ℝ)/n ≤ power n (-3) 20
