module

public import PermExit1P2.TreeScale
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

variable {src : P2NumericInterface}

def patternRatio (m u h : ℕ) (x : ℝ) :=
  ∏ q ∈ range 2, (1-((h:ℝ)-x)/((m:ℝ)-u-q))/(1-x/((u:ℝ)+1+q))

def maxPattern (e : EndPlan src) (T : ℕ) := ⌊2*(T:ℝ)/e.quadratic.c₃⌋₊

structure QuadScale (n : ℕ) (e : EndPlan src) where
  sel : SelectScale n e
  size : let T := sel.tree.T
         2*T ≤ n ∧ 16 ≤ (sam/2)^2*n ∧ 2*(T+maxPattern e T) ≤ n
  touch : ∀ z ∈ Set.Icc (1:ℝ) n, (sam/2)^2*n*z/8-z ≥ e.quadratic.c₃*n*z ∧
    1/e.quadratic.cut < e.quadratic.c₃/8
  internal : ∀ N : ℕ, n ≤ N+sel.tree.T+maxPattern e sel.tree.T → N ≤ n →
    ∀ z ∈ Set.Icc (N/(16*e.quadratic.cut)) N, (sam/2)^2*z^2/4-z-sel.tree.T*(n:ℝ) ≥ (sam/2)^2*z^2/8
  room : ∀ m u, reachable n sel.tree.T m u →
    let h := maxPattern e sel.tree.T
    h+2 ≤ u ∧ h+2+u ≤ m ∧ mixRoom m u e.span.L
  C_quad : ℝ
  tangent : 0 < C_quad ∧ ∀ m u, reachable n sel.tree.T m u → ∀ h ≤ maxPattern e sel.tree.T,
    let θ := (u:ℝ)/m
    let x := h*θ
    let f := patternRatio m u h
    |f x-1| ≤ C_quad*h/(n:ℝ)^2 ∧ |n*deriv f x*θ*(1-θ)-2| ≤ C_quad*(1+(sel.tree.T:ℝ))/n
  cost : let b : ℝ := (e.span.L:ℝ)+3
         let K := sel.tree.longFine.caps.K
         60*maxPattern e sel.tree.T*(2*K+2*b+4)/n ≤ (120/e.quadratic.c₃)*(2*K+2*b+4)*sel.tree.T/n

variable {n : ℕ} {e : EndPlan src}

def QuadScale.T (a : QuadScale n e) := a.sel.tree.T
def QuadScale.hMax (a : QuadScale n e) := maxPattern e a.T

def tailCap (n T h : ℕ) := 2*((T:ℝ)+1)*exp (-2*power n 4 3/(max T h:ℕ))

structure ReturnScale (n : ℕ) (e : EndPlan src) where
  quad : QuadScale n e
  fixed : e.traceStart ≤ n ∧ 4 < coarseOrder n ∧ (coarseOrder n:ℝ) ≤ 4*√n*log n
  weights : ∀ m u, reachable n quad.T m u →
    let a := ((m:ℝ)-u-2)/((m:ℝ)-u)
    let b := ((u:ℝ)+2)/u
    0 < a ∧ a ≤ 1 ∧ 1 ≤ b ∧ 1-8/(n:ℝ) ≤ a ∧ b ≤ 1+8/(n:ℝ)
  change : (1+8/(n:ℝ))^quad.T ≤ 1+16*(quad.T:ℝ)/n ∧
    1-8*(quad.T:ℝ)/n ≤ (1-8/(n:ℝ))^quad.T ∧ (1+16*(quad.hMax:ℝ)/n)^2 ≤ 2
  normal : ∀ N : ℕ, n ≤ N+quad.T+quad.hMax → N ≤ n → ∀ s, window n s →
    ∀ j : ℤ, |(j:ℝ)-N*(s:ℝ)/n| ≤ 2*power n 2 3 →
      0 ≤ j ∧ j+2 ≤ (N:ℤ) ∧ |(j:ℝ)-(N:ℝ)/2| ≤ 16*power n 3 4
  endCost : 0 < e.span.ζ ∧ e.span.ζ ≤ 1 ∧ 4*e.quadratic.trace*e.span.ζ ≤ e.quadratic.cost*√e.span.ζ
  C_ret : ℝ
  positive : 1 ≤ C_ret ∧ quad.C_quad ≤ C_ret

def ReturnScale.exception (r : ReturnScale n e) := tailCap n r.quad.T r.quad.hMax

def ReturnScale.residual (r : ReturnScale n e) :=
  r.C_ret*(n*r.exception+((r.quad.T:ℝ)+r.quad.hMax+1)/n+1/√(log n)+(log n)^2/n+
    (power n (-1) 4+√(log n/n))*log n+power n 3 4*√(log n)*(power n (-4) 5+(n:ℝ)^(-3:ℤ)))

def sameReturns {m} (a : ReturnScale n e) (b : ReturnScale m e) :=
  let v := a.quad.sel.tree
  let w := b.quad.sel.tree
  v.long = w.long ∧ v.rates = w.rates ∧ v.raised.rates = w.raised.rates ∧
    v.opening.data = w.opening.data ∧ v.opening.gap.constants = w.opening.gap.constants ∧
    a.quad.C_quad = b.quad.C_quad ∧ a.C_ret = b.C_ret

def planError {N : ℕ} (family : ∀ m, N ≤ m → ReturnScale m e) (i : ℕ) :=
  if h : N ≤ i then (family i h).quad.sel.tree.selectionError + (family i h).residual else 0

structure NumericPlan (src : P2NumericInterface) where
  «end» : EndPlan src
  N : ℕ
  base : max 3 «end».base.N ≤ N
  «at» : ∀ m, N ≤ m → ReturnScale m «end»
  uniform : ∀ m h, sameReturns («at» m h) («at» N le_rfl)
  limit : ∀ ε : ℝ, 0 < ε → ∃ M ≥ N, ∀ m ≥ M, 0 ≤ planError «at» m ∧ planError «at» m < ε

def NumericPlan.c₀ (p : NumericPlan src) := p.end.base.caps.bias
def NumericPlan.remainder (p : NumericPlan src) := planError p.at

structure LocalNumeric (p : NumericPlan src) (n : ℕ) : Type where
  large : p.N ≤ n
  margin : |p.remainder n| < p.c₀/6
  room : (n:ℝ) > 1/p.c₀
  reflection : ∀ s : ℕ, s+2 ≤ n → |(s:ℝ)-(n:ℝ)/2| ≤ 4*power n 3 4+2 →
    |((n:ℝ)-s-2)-(n:ℝ)/2| ≤ 4*power n 3 4+4

def LocalNumeric.all {p : NumericPlan src} (a : LocalNumeric p n) := p.at n a.large

theorem NumericPlan.eventuallyLocal (p : NumericPlan src) :
    ∃ M ≥ p.N, ∀ m ≥ M, Nonempty (LocalNumeric p m) := by
  have hp : 0 < p.c₀ := (p.end.base.uniform p.end.base.N le_rfl).2.1
  obtain ⟨N,hN,h⟩ := p.limit (p.c₀/6) (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt (1/p.c₀)
  refine ⟨max N K, hN.trans (le_max_left _ _), fun m hm => ?_⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp hm
  have he := h m ha
  refine ⟨⟨hN.trans ha, ?_, hK.trans_le (by exact_mod_cast hb), ?_⟩⟩
  · exact (abs_of_nonneg he.1).trans_lt he.2
  · intro s _ hs
    rw [abs_le] at hs ⊢
    constructor <;> linarith
