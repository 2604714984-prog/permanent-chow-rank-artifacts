module

public import PermExit1P2.Scales

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

def smallSpan (n : ℕ) := ⌊√(n:ℝ)⌋₊ + 1

structure TinyConstants where
  ratio : ℝ
  logCap : ℝ
  lex : ℝ

structure TinyScale (n : ℕ) where
  subboard : let t := smallSpan n + 2
             3 ≤ n ∧ n < t^2 ∧ t ≤ n
  layers : ∀ s, window n s → s+smallSpan n+2 ≤ n ∧ ∀ j ∈ Icc s (s+smallSpan n+1),
    0 < adjacentSize n j ∧ adjacentSize n j ≤ ⌊sam*n⌋₊ ∧ n.choose j ≤ 2*n.choose (j+1)
  loss : 2*smallSpan n*(n:ℝ)^(-98:ℤ) ≤ 1/2
  constants : TinyConstants
  ratio : 0 < constants.ratio ∧ ∀ s, window n s →
    (1+(n:ℝ)^(-2:ℤ))*layerRatio n s 2/layerRatio n (s+smallSpan n) 2 ≤ 1+constants.ratio/√n
  logCap : 0 < constants.lex ∧ constants.lex ≤ 1 ∧ 0 < constants.logCap ∧
    smallSpan n*log (2*n)+(constants.ratio*√n+1)/constants.lex ≤ constants.logCap*√n*log n

structure MomentCaps where
  win : ℝ
  mom : ℝ
  C : ℝ
  K : ℝ
  err : ℝ
  bad : ℝ

def MomentCaps.badRatio {n : ℕ} (v : MomentCaps) (a : TinyScale n) :=
  n*exp (-v.bad*power n 11 20+a.constants.logCap*√n*log n)

def momentOrder (n : ℕ) (y : ℝ) := 2*⌈log (n/y)⌉₊

variable {src : P2NumericInterface}

def HighScale.trace {n b c d} (H : HighScale src n b c d) (w l : ℝ) :=
  let D := degreeD b d H.constants.k
  src.tracePair D (H.constants.γ/D) w l

def commonDrift {n b : ℕ} {c : ℝ} (H : ∀ d, oddDegree d → HighScale src n b c d) :=
  ∃ c₃ c₅ : ℝ, ∀ d hd, (H d hd).prefix.drift = driftStar b c₃ c₅

structure MomentScale (src : P2NumericInterface) (n b : ℕ) where
  high : ∀ d, oddDegree d → HighScale src n b sam d
  same : commonDrift high
  tiny : TinyScale n
  caps : MomentCaps
  positive : 0 < caps.win ∧ 0 < caps.mom ∧ 0 < caps.C ∧ 0 < caps.err ∧
    0 < caps.bad ∧ caps.C+2*b+4 ≤ caps.K
  trace : ∀ d hd, let pair := (high d hd).trace caps.win caps.mom
                  pair.2 ≤ n ∧ pair.1 ≤ caps.err
  window : ∀ d hd, let H := high d hd
                   ∀ t h N, afterCut n t h N H.constants.CH →
                   ∀ s, Perm86.P2.window n s → ∀ z : ℕ, z ≤ t →
                   |(z:ℝ)-t*(s:ℝ)/n| ≤ power n 3 4 → ∀ f : ℕ, f ≤ h →
                   let j := (s:ℝ)-z+b-f
                   0 ≤ j ∧ j+degreeD b d H.constants.k ≤ N ∧ |j-N/2| ≤ caps.win*power n 3 4
  order : ∀ y ∈ Set.Icc (exp (-tiny.constants.logCap*√n*log n)) (3/4),
    let l := momentOrder n y
    4 < l ∧ log n ≤ l ∧ (l:ℝ) ≤ caps.mom*√n*log n ∧
    (power n 1 4 < l → power n 1 4/3 ≤ log (1/y))
  relative : 0 < caps.bad ∧ caps.bad ≤ 1/2
  powers : (-1/4+1/8+1/20:ℝ) = -3/40 ∧ (-1/4+3/80+3/16:ℝ) = -1/40
  absorb : caps.err*(caps.badRatio tiny+power n (-1) 20+power n (-3) 40+
    power n (-1) 40*log n+power n (-1) 4*(log n)^2) ≤ 1/2 ∧ 2*(caps.err+2) ≤ caps.C
  rootBound : 0 < (caps.C+2)/tiny.constants.lex

def MomentScale.root {n b} (a : MomentScale src n b) := (a.caps.C+2)/a.tiny.constants.lex
def MomentScale.badRatio {n b} (a : MomentScale src n b) := a.caps.badRatio a.tiny

structure CoarseCaps where
  win : ℝ
  mom : ℝ
  big : ℝ

def coarseOrder (n : ℕ) := 2*⌈log n⌉₊

structure CoarseScale (src : P2NumericInterface) (n : ℕ) where
  mode : 4 < coarseOrder n
  high : ∀ d, oddDegree d → HighScale src n 3 (1/32) d
  same : commonDrift high
  caps : CoarseCaps
  trace : 0 < caps.win ∧ 0 < caps.mom ∧ 0 < caps.big ∧
    (coarseOrder n:ℝ) ≤ caps.mom*√n*log n ∧
    ∀ d hd, let pair := (high d hd).trace caps.win caps.mom
            pair.2 ≤ n ∧ 4*pair.1 ≤ caps.big
  absorb : caps.big*(power n (-1) 5*√(log n)+power n (-1) 20) ≤ 1/2 ∧
    2*exp (-power n 11 20) ≤ log n/n

def sameHigh {n m b : ℕ} {c : ℝ} (a : ∀ d, oddDegree d → HighScale src n b c d)
    (z : ∀ d, oddDegree d → HighScale src m b c d) :=
  ∀ d hd, (a d hd).constants = (z d hd).constants ∧ (a d hd).prefix.drift = (z d hd).prefix.drift

structure FixedDegreePlan (src : P2NumericInterface) (b : ℕ) (_hb : 3 ≤ b) where
  N : ℕ
  large : 3 ≤ N
  fine : ∀ n, N ≤ n → MomentScale src n b
  coarse : b=3 → ∀ n, N ≤ n → CoarseScale src n
  uniform : ∀ n m hn hm, (fine n hn).caps = (fine m hm).caps ∧
    (fine n hn).tiny.constants = (fine m hm).tiny.constants ∧ sameHigh (fine n hn).high (fine m hm).high
  uniformCoarse : ∀ h n m hn hm, (coarse h n hn).caps = (coarse h m hm).caps ∧
    sameHigh (coarse h n hn).high (coarse h m hm).high
  limit : ∀ ε : ℝ, 0 < ε → ∃ M, ∃ h : N ≤ M, ∀ n, ∀ hn : M ≤ n, (fine n (h.trans hn)).badRatio ≤ ε

structure FourConstants where
  k : ℕ
  K : ℝ
  mix : ℝ
  influence : ℝ
  gap : ℝ

structure FourScale (src : P2NumericInterface) (n : ℕ) (a ξ C : ℝ) where
  args : 0 < ξ ∧ ξ ≤ 1/2 ∧ 0 < a ∧ a < 1/100 ∧ 0 < C
  constants : FourConstants
  trunc : 0 < constants.K ∧ 2*constants.K/((constants.k:ℝ)+1) < ξ*(1-ξ)/2
  johnson : let p := src.johnsonTriple constants.k ξ constants.K
            p.2.1 = constants.influence ∧ 3 ≤ p.2.2 ∧ 2*p.2.2 ≤ n ∧
            0 < constants.influence ∧ 0 < p.1
  room : ∀ m : ℕ, n ≤ 2*m → m ≤ 2*n → ∀ u : ℕ, |(u:ℝ)-m/2| ≤ a*m/32 →
    0 < u ∧ u+3 ≤ m ∧ 1/3 ≤ (u:ℝ)/m ∧ (u:ℝ)/m ≤ 2/3 ∧ 1 ≤ ⌊a*m/32⌋₊ ∧
    2*|(u:ℝ)-m/2|+⌊a*m/32⌋₊+10 < a*m/4
  transfer : 1 ≤ constants.mix ∧ 2*constants.mix/n < constants.influence/16 ∧
    0 < constants.gap ∧ constants.gap ≤ constants.influence/(16*constants.mix)

structure ThreeCaps where
  logRoot : ℝ
  density : ℝ
  K : ℝ
  bias : ℝ
  read : ℝ

structure ThreeStepPlan (src : P2NumericInterface) where
  three : FixedDegreePlan src 3 le_rfl
  caps : ThreeCaps
  root : caps.K = (three.fine three.N le_rfl).caps.K ∧ 0 < caps.logRoot ∧
    0 < caps.density ∧ caps.density ≤ min (1/4) (exp (-caps.logRoot))
  N : ℕ
  large : three.N ≤ N
  four : ∀ n, N ≤ n → FourScale src n (sam/2) caps.density caps.K
  uniform : ∀ n hn, (four n hn).constants = (four N le_rfl).constants ∧
    0 < caps.bias ∧ caps.bias ≤ (four n hn).constants.gap
  read : caps.read = 2*caps.K/3 ∧ 0 < caps.read
  logSource : caps.logRoot = (three.fine three.N le_rfl).root
