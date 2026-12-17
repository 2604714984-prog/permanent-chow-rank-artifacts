module

public import PermExit1P3.Core

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real Finset

def endW (n : ℕ) (a : Bool) := if a then n-n/2 else n/2
def primary (n : ℕ) := endW n true - 2
def narrowRadius (n : ℕ) := ⌈√(20*(n:ℝ)*log n)⌉₊
def narrowHead (n l : ℕ) := align (n/2-narrowRadius n) l
def sources (l : ℕ) := (range l).filter (fun j => j%2=l%2)
def armSum (n : ℕ) (a : Bool) (f : ℕ → ℝ) := ∑ j ∈ sources (endW n a), f j
def both (n : ℕ) (f : ℕ → ℝ) := armSum n false f + armSum n true f
def layer (n j : ℕ) : ℝ := n.choose j
def massBefore (n : ℕ) (start : ℕ → ℕ) : ℝ :=
  ∑ a : Bool, ∑ j ∈ sources (endW n a), if j < start (endW n a) then layer n j else 0
def beta (n : ℕ) (start : ℕ → ℕ) : ℝ :=
  center n / (layer n (primary n))^2 * massBefore n start
def midWidth (n : ℕ) := 562*n/1000
def midCount (n : ℕ) : ℝ := (midWidth n + cut n - 1).choose (cut n)
def eta (n : ℕ) : ℝ :=
  ((2:ℝ)^(-(n:ℝ)/50) + 8*n*exp (-16*√n)) * L_n_cost n
def decay (n : ℕ) : ℝ := (2:ℝ)^(-(n:ℝ)/20000)
def power4 (n : ℕ) : ℝ := 1/(n:ℝ)^4
def power5 (n : ℕ) : ℝ := 1/(n:ℝ)^5
def outsideRate (n : ℕ) : ℝ := 8/(n:ℝ)^19

structure WWindowBounds (n : ℕ) : Prop where
  n3 : 3 ≤ n
  ends : center n = n.choose (endW n true)
  radii : 0 < narrowRadius n ∧ narrowRadius n ≤ radius n ∧ radius n ≤ n/2
  heads : ∀ a, let l := endW n a
    2 ≤ headAt n l ∧ headAt n l ≤ narrowHead n l ∧ narrowHead n l ≤ l ∧
    7/16 ≤ ((n:ℝ)-headAt n l)/n ∧ ((n:ℝ)-headAt n l)/n ≤ 9/16
  last : ∀ a, let l := endW n a
    let p := l-2
    p+2=l ∧ 5 ≤ p ∧ headAt n l + 2 ≤ p ∧ p+5 ≤ n ∧ p ≤ n/2-1
  cuts : ∀ a, let l := endW n a
    1 ≤ cut n ∧ cut n ≤ align (cut n) l ∧ align (cut n) l ≤ headAt n l
  source : ∀ a, ∀ j ∈ sources (endW n a), headAt n (endW n a) ≤ j →
    |(j:ℝ)-n/2| ≤ 4*(n:ℝ)^(3/4:ℝ)+2 ∧ |((n-j-2:ℕ):ℝ)-n/2| ≤ 4*(n:ℝ)^(3/4:ℝ)+4
  mass : 0 < center n ∧ center n ≤ G n ∧ both n (layer n) + center n = G n

structure WBoardScale (n : ℕ) : Prop where
  window : WWindowBounds n
  each : ∀ a, BoardScale n (endW n a - 2) (endW n a)
  main : primary n + 2 = endW n true ∧ n-primary n = n/2+2
  absorb : 100*(n:ℝ)^2 ≤ exp (8*√n)

def entropyNum (u : ℕ) := u^u
def entropyDen (u : ℕ) := 390^390*(u-390)^(u-390)
def qNum (u : ℕ) := (entropyNum 1000)^2 * entropyDen u
def qDen (u : ℕ) := (entropyDen 1000)^2 * 2^1000 * entropyNum u

structure EntropyConstants : Prop where
  upper : entropyNum 1000 < 2^980 * entropyDen 1000
  middle : 2^100 * (qDen 952)^1000 < (qNum 952)^1000 ∧
    (qNum 952)^1000 < 2^140 * (qDen 952)^1000
  tail : 2^494 * (qDen 890)^10 < (qNum 890)^10 ∧
    (qNum 890)^10 < 2^495 * (qDen 890)^10

theorem entropyConstants : EntropyConstants := by
  constructor
  · decide +kernel
  · have a : 2 * (qDen 952)^10 < (qNum 952)^10 := by decide +kernel
    have b : (qNum 952)^50 < 2^7 * (qDen 952)^50 := by decide +kernel
    generalize qDen 952 = x at a b ⊢
    generalize qNum 952 = y at a b ⊢
    have c := Nat.pow_lt_pow_left a (by decide : 100 ≠ 0)
    have d := Nat.pow_lt_pow_left b (by decide : 20 ≠ 0)
    rw [mul_pow,← pow_mul x,← pow_mul y] at c
    rw [mul_pow,← pow_mul x,← pow_mul y,← pow_mul (2:ℕ)] at d
    rw [show 10*100 = (1000:ℕ) by decide] at c
    rw [show 7*20 = (140:ℕ) by decide, show 50*20 = (1000:ℕ) by decide] at d
    exact ⟨c,d⟩
  · constructor <;> decide +kernel

def binaryEntropy (x : ℝ) := -(x*log x + (1-x)*log (1-x))/log 2

structure Entropy28 (n : ℕ) : Prop where
  boards : WBoardScale n
  cuts : 1 ≤ cut n ∧ cut n < n ∧ 1 ≤ midWidth n ∧
    ((midWidth n:ℝ)+cut n)/((n:ℝ)-cut n) < 4
  entropy : EntropyConstants
  rounding : ∀ m ∈ ({n,midWidth n+cut n-1,n/2+cut n-1} : Finset ℕ),
    let t := (2:ℝ)^((m:ℝ)*binaryEntropy ((cut n:ℝ)/m))
    0 < cut n ∧ cut n < m ∧ t/(m+1) ≤ layer m (cut n) ∧ layer m (cut n) ≤ t
  early : beta n (align (cut n)) ≤ 8*n*layer n (cut n)/center n ∧
    8*n*layer n (cut n)/center n ≤ (2:ℝ)^(-(n:ℝ)/50)
  middle : ((G n:ℝ)+center n)*midCount n/(layer n (cut n))^2 +
    8*midCount n/layer n (cut n)+beta n (align (cut n)) ≤ decay n
  outside : beta n (headAt n) ≤ 8*n*exp (-16*√n)
  narrow : beta n (narrowHead n) ≤ outsideRate n
  transfer : eta n ≤ exp (-12*√n) ∧ 2*eta n ≤ exp (-8*√n) ∧ eta n ≤ power4 n
  tail : TailCoeff n (center n) < 1/2

end PermExit1P3
