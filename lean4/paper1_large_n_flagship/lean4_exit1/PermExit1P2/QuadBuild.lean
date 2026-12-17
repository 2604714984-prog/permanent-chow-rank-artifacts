module

public import PermExit1P2.QuadReady

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

variable {e : EndPlan src} {n T : ℕ}

def quadPrice (e : EndPlan src) := 2784*(2+2/e.quadratic.c₃)

theorem internalEnough (a : quadReady e n T)
    (N : ℕ) (hN : n ≤ N+T+maxPattern e T) (hu : N ≤ n)
    (z : ℝ) (hz : z ∈ Set.Icc (N/(16*e.quadratic.cut)) N) :
    (sam/2)^2*z^2/4-z-T*(n:ℝ) ≥ (sam/2)^2*z^2/8 := by
  have h := Ratio.wideSmall a.1 e.order.1
  have hp : 0 ≤ power n 3 4 := by unfold power;positivity
  have m : (n:ℝ) ≤ (N:ℝ)+T+maxPattern e T := by exact_mod_cast hN
  have b : (N:ℝ) ≤ n := by exact_mod_cast hu
  have y : (n:ℝ) ≤ 2*N := by linarith [Nat.cast_nonneg (α:=ℝ) e.span.L, Nat.cast_nonneg (α:=ℝ) T,Nat.cast_nonneg (α:=ℝ) (maxPattern e T)]
  have c := Quad.cutPositive e
  have l : (n:ℝ) ≤ z*(32*e.quadratic.cut) := by
    linarith [(div_le_iff₀ (by positivity : 0 < 16*e.quadratic.cut)).mp hz.1]
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) l 2) (sq_nonneg (sam/2))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (32*e.quadratic.cut)^2)
  linarith only [g,mul_le_mul_of_nonneg_right a.2.2 (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right (hz.2.trans b) (sq_nonneg (32*e.quadratic.cut))]

theorem makeQuad (s : SelectScale n e) (a : quadReady e n s.tree.T) :
    ∃ q : QuadScale n e, q.sel = s ∧ q.C_quad = quadPrice e := by
  let T := s.tree.T
  let H := maxPattern e T
  let d := e.quadratic.c₃
  have p : 0 < d := Quad.cThreePos e
  have k := Quad.cutPositive e
  have l := Ratio.wideSmall a.1 e.order.1
  have z : 0 ≤ power n 3 4 := by unfold power;positivity
  have t := Nat.cast_nonneg (α:=ℝ) s.tree.T
  have m := Nat.cast_nonneg (α:=ℝ) (maxPattern e s.tree.T)
  have b := Nat.cast_nonneg (α:=ℝ) e.span.L
  have h : 8*(2+(H:ℝ)+T) ≤ n := by unfold H T;linarith
  have g : 2*(T+H) ≤ n := by
    exact_mod_cast (show 2*((T:ℝ)+H) ≤ n by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have d₁ : 1152 ≤ quadPrice e := by
    change 1152 ≤ 2784*(2+2/d)
    linarith [show 0 < 2/d by positivity]
  refine ⟨⟨s,⟨(Nat.le_of_lt s.tree.time.1),a.2.1,g⟩,?_,internalEnough a,?_,
    quadPrice e,⟨by linarith,?_⟩,?_⟩,rfl,rfl⟩
  · intro v hv
    constructor
    · rw [e.interior.1]
      linarith only [mul_le_mul_of_nonneg_right a.2.1 (show 0 ≤ v by linarith [hv.1])]
    · rw [div_lt_div_iff₀ k (by norm_num : (0:ℝ)<8)]
      linarith only [(div_lt_iff₀ (Quad.cThreePos e)).mp e.interior.2.1]
  · intro i j r
    exact (Ratio.wideRoom a.1 e.order.1 r).2.2.2.2.2
  · intro i j r y hy
    obtain ⟨lo,up,extra,u,v,_⟩ := Ratio.wideRoom a.1 e.order.1 r
    have hh : (y:ℝ) ≤ H := by exact_mod_cast hy
    obtain ⟨f₁,f₂⟩ := Ratio.both (T:=T) (h:=y) (by exact_mod_cast (show 1 ≤ n by
      have := s.tree.raised.head.1;omega)) lo up u v extra (by linarith)
    refine ⟨f₁.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right d₁
      (by positivity)) (by positivity)), f₂.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
    change 2784*(2+(y:ℝ)+T) ≤ 2784*(2+2/d)*(1+(T:ℝ))
    have h₀ : (y:ℝ) ≤ (2/d)*T := hh.trans (maxBound e T)
    linarith [show 0 < 2/d by positivity,Nat.cast_nonneg (α:=ℝ) T]
  · let R := 2*s.tree.longFine.caps.K+2*((e.span.L:ℝ)+3)+4
    have km := s.tree.caps.2.2.1
    have hr : 0 ≤ R := by
      unfold R TreeScale.longFine
      push_cast at km
      linarith [Nat.cast_nonneg (α:=ℝ) e.span.L]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    change 60*H*R ≤ (120/d)*R*T
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (maxBound e T)
      (by norm_num : (0:ℝ) ≤ 60)) hr).trans_eq (by unfold d;ring)

