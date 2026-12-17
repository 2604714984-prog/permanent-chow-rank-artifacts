module

public import PermExit1P2.Urn
public import PermExit1P2.Drift
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

def sam : ℝ := (2:ℝ)^(-16001:ℤ)
def power (n : ℕ) (a b : ℝ) := (n:ℝ)^(a/b)
def window (n s : ℕ) := |(s:ℝ)-(n:ℝ)/2| ≤ 4*power n 3 4 + 10
def layerRatio (n s a : ℕ) : ℝ := (n.choose (s+a) : ℝ) / n.choose s

def binEvent (n : ℕ) (p : ℝ) (E : ℕ → Prop) [DecidablePred E] : ℝ :=
  ∑ i ∈ range (n+1), if E i then (n.choose i:ℝ)*p^i*(1-p)^(n-i) else 0

def sampleFailure (n k : ℕ) (y q ε : ℝ) : ℝ :=
  let t := ⌊(1-ε)*n⌋₊
  let r := ⌊q*n⌋₊
  (∑ l ∈ range (t+1), hyperMean n k l fun i =>
    if ((k:ℝ)-i)/((n:ℝ)-l) ∈ Set.Icc (1/4:ℝ) (3/4) then 0 else 1) +
  hyperMean n (n-k) t (fun i => if i < r then 1 else 0) + binEvent n y (r < ·)

structure SampleRates where
  y : ℝ
  q : ℝ
  ε : ℝ

def SampleRates.tail (r : SampleRates) (n : ℕ) :=
  sSup {v : ℝ | ∃ k : ℕ, window n k ∧ v = sampleFailure n k r.y r.q r.ε}

def SampleRates.bad (r : SampleRates) (n : ℕ) := 8*power n (-1) 8 + r.tail n
def SampleRates.error (r : SampleRates) (n : ℕ) (x : ℝ) :=
  r.bad n / ((1-r.bad n)*log (r.y/x))

structure SampleScale (n : ℕ) (x : ℝ) where
  rates : SampleRates
  order : 0 < x ∧ x < rates.y ∧ rates.y < rates.q ∧ rates.q < (1-rates.ε)/2 ∧
    0 < rates.ε ∧ rates.ε < 1
  head : 2 ≤ n ∧ ∀ k : ℕ, window n k →
    7/16 ≤ (k:ℝ)/n ∧ (k:ℝ)/n ≤ 9/16 ∧ (1-rates.ε)*k/n+rates.q < 1 ∧
    rates.q < (1-rates.ε)*(1-(k:ℝ)/n)
  sample : 1 ≤ ⌊sam*n⌋₊ ∧ ∀ B ∈ Set.Icc 0 (power n (-1) 8),
    2*n*(18*B)^2000 ≤ B*(n:ℝ)^(-100:ℤ)
  positive : 0 < rates.bad n ∧ rates.bad n < 1
  forced : ∀ h : ℕ, rates.error n x ≤ (x^h)⁻¹ * rates.error n x

def SampleScale.tail {n x} (s : SampleScale n x) := s.rates.tail n
def SampleScale.bad {n x} (s : SampleScale n x) := s.rates.bad n
def SampleScale.error {n x} (s : SampleScale n x) := s.rates.error n x

def adjacentSize (m v : ℕ) := if 2*v < m then m-2*v else 2*v+2-m
def prefixLimit (n : ℕ) := ⌊3*power n 19 20⌋₊
def halfSample (n : ℕ) (c : ℝ) := ⌊c*n⌋₊ / 2

def reachable (n t m u : ℕ) : Prop :=
  ∃ l s z : ℕ, l ≤ t ∧ window n s ∧ z ≤ l ∧ m+l=n ∧ u+z=s

def mixRoom (m u L : ℕ) : Prop :=
  |(u:ℝ)/m-1/2| ≤ 1/(50*L:ℝ) ∧ ∀ j : ℕ, j < L →
    0 < (m:ℝ)-1-u-j ∧ ((u:ℝ)+j+1)/((m:ℝ)-1-u-j) ≤ 1+1/(10*L:ℝ)

structure PrefixScale (n b : ℕ) (c : ℝ) where
  fixed : 3 ≤ b ∧ (c = 1/32 ∨ c = sam)
  sample : let r := ⌊c*n⌋₊
           let M := halfSample n c
           1 < M ∧ prefixLimit n + M ≤ r
  depth : (⌈power n 19 20⌉₊:ℝ) < 2*power n 19 20 ∧ 2*power n 19 20+1 ≤ 3*power n 19 20
  adjacent : ∀ m u, reachable n (prefixLimit n) m u →
    b+2 ≤ u ∧ u+b+2 ≤ m ∧ ∀ v ∈ Icc u (u+b),
      0 < adjacentSize m v ∧ adjacentSize m v + 1 ≤ halfSample n c
  repin : ∀ m : ℕ, m ≤ n → n ≤ m + prefixLimit n →
    let M : ℝ := halfSample n c
    max (1/M) (m/(M*(M-1))) ≤ 32/(c^2*n)
  mix : ∀ m u, reachable n (prefixLimit n) m u → ∀ L, 1 ≤ L → L+2 ≤ b → mixRoom m u L
  linearCut : ∀ a : ℝ, a=c ∨ a=c/2 → ∀ m : ℕ, m ≤ n → n ≤ m + prefixLimit n →
    let k := ⌊a*m/32⌋₊
    1 ≤ k ∧ k + ⌊a*m/2⌋₊ ≤ ⌊a*m⌋₊ ∧
    8*power n 3 4+24+3*power n 19 20+k+2*b < a*m/4
  drift : ℝ
  discount : 0 < drift ∧ 1/2 ≤ ((1+drift/n)^⌈2*power n 19 20⌉₊)⁻¹

def oddDegree (d : ℕ) := d=3 ∨ d=5
def etaZ : ℚ :=
  let a : ℚ := 1/(16^3*4*1000*2000*6*6)
  let b : ℚ := min ((4985/(10000*16:ℚ))^5/120) (1/(16000*16:ℚ)^5/480)
  min a b / 2

/-- 数值接口只绑定前驱选定的数。迹和谱估计的适用性另证。 -/
structure P2NumericInterface where
  NZ : ℕ
  rationalZ : 0 < etaZ ∧ 2 ≤ NZ ∧ ∀ n ≥ NZ, 64000*16 ≤ n ∧ ∀ d, oddDegree d →
    (Nat.choose (n+d-1) d:ℚ) - n.choose d ≤ etaZ*n^d
  tracePair : ℕ → ℝ → ℝ → ℝ → ℝ × ℕ
  tracePos : ∀ d c w l, 1 ≤ d → 0 < c → 0 < w → 0 < l →
    0 < (tracePair d c w l).1 ∧ 1 ≤ (tracePair d c w l).2
  johnsonTriple : ℕ → ℝ → ℝ → ℝ × ℝ × ℕ

structure HighConstants where
  cut : ℕ
  k : ℕ
  CH : ℝ
  c₂ : ℝ
  γ : ℝ
  iter : ℝ

def degreeD (b d k : ℕ) := (b+1)*d+1+2*k
def stepsJ (b d k : ℕ) := (b+1)*((d+1)/2)+k
def afterCut (n t h N : ℕ) (C : ℝ) :=
  (t:ℝ) ≤ 2*power n 19 20 ∧ (h:ℝ) ≤ C*log n ∧ N+t+h=n

structure HighScale (src : P2NumericInterface) (n b : ℕ) (c : ℝ) (d : ℕ) where
  «prefix» : PrefixScale n b c
  count : oddDegree d ∧ src.NZ ≤ n
  constants : HighConstants
  degree : 2*stepsJ b d constants.k = degreeD b d constants.k + b
  order : 1 ≤ constants.cut ∧ 1/(constants.cut:ℝ) < min ((etaZ:ℝ)/8) (c^2/4096) ∧
    2*((b+1)*d+1)*constants.cut+2 < constants.k
  room : ∀ s, window n s →
    let q := stepsJ b d constants.k
    s+2*q ≤ n ∧ 0 < constants.iter ∧
      (1+(n:ℝ)^(-2:ℤ))^(q-1)*layerRatio n s 2^q/layerRatio n s (2*q) ≤ 1+constants.iter/n
  odd : 0 < constants.CH ∧ ∀ t h N, afterCut n t h N constants.CH →
    (n:ℝ)/2 ≤ N ∧ ((t:ℝ)+h)*Nat.choose (n-1) (d-1)+
      ((N:ℝ)/constants.cut+degreeD b d constants.k)*Nat.choose (N-1) (d-1) ≤ (etaZ:ℝ)*n^d/2
  internal : ∀ t h N, afterCut n t h N constants.CH →
    let D := degreeD b d constants.k
    let A : ℝ := 4*D*constants.cut
    ∀ z ∈ Set.Icc ((N:ℝ)/(4*A)) N, (c*z/8)^2/4-z-t*(n:ℝ)-D*N ≥ c^2*z^2/512
  avoid : ∀ N : ℕ, (n:ℝ)/2 ≤ N → N ≤ n →
    let D := degreeD b d constants.k
    (D:ℝ) ≤ c*N/16 ∧ ((N:ℝ)/constants.cut+D)*N ≤ c^2*N^2/1024
  margin : let D := degreeD b d constants.k
           let A : ℝ := 4*D*constants.cut
           let R := ((etaZ:ℝ)/2)^(b+1)*(c^2/(512*(4*A)^2))^constants.k / D.factorial
           0 < constants.γ ∧ constants.γ < constants.c₂ ∧ constants.c₂ ≤ c*R/64
