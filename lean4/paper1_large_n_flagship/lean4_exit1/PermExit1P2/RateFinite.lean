module

public import PermExit1P2.RateLimit

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Starting Quad Filter
open scoped Topology

variable {z : EndPlan src}

theorem algebra {Q D A E B S h t w : ℝ}
    (q : 0 ≤ Q) (d : 0 ≤ D) (a : 0 ≤ A) (e : 0 ≤ E) (b : 0 ≤ B) (s : S ≤ B)
    (p : 0 ≤ h) (g : 0 ≤ t) (i : h ≤ w) (j : t ≤ w) :
    Q*h+(2+Q*t)*(A*(S+E)+60*D*h) ≤
      2*A*S+(Q*w+(2+Q*w)*(A*E+60*D*w)+Q*w*A*B) := by
  have u := mul_le_mul_of_nonneg_left j q
  have v := mul_le_mul_of_nonneg_left i q
  have r := mul_le_mul_of_nonneg_left i (by positivity : 0 ≤ 60*D)
  have l := mul_le_mul (add_le_add (le_refl (2:ℝ)) u) (add_le_add (le_refl (A*E)) r)
    (by positivity) (by have := p.trans i;positivity)
  have m := (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ Q*t*A)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u a) b)
  linarith only [l,v,m]

def budget (a : QuadScale n z) :=
  2*a.sel.tree.longFine.caps.K+4*((z.span.L:ℝ)+3)+8

theorem finite (a : QuadScale n z) {S : ℝ} (s : S ≤ siteBudget z) :
    let w := width z a.sel.tree.opening.data.T n
    (n:ℝ)*allowance a (S+setEnvelope z (sizeRate z) n) ≤
      2*unitCost z*S+extraCost z a.C_quad (budget a) w n := by
  intro w
  have hn : 1 ≤ n := by have := a.sel.tree.time.1;omega
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have u : ((a.T:ℝ)+a.hMax+1)/n ≤ w := spread z a.sel.tree.opening.data.T hn
  have l : (a.hMax:ℝ)/n ≤ w := le_trans (div_le_div_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α:=ℝ) a.T]) pn.le) u
  have j : (1+(a.T:ℝ))/n ≤ w := le_trans (div_le_div_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α:=ℝ) a.hMax]) pn.le) u
  have d : 0 ≤ budget a := by
    have m := a.sel.tree.longFine.positive
    unfold budget
    linarith [m.2.2.1,m.2.2.2.2.2,Nat.cast_nonneg (α:=ℝ) z.span.L,
      Nat.cast_nonneg (α:=ℝ) (z.span.L+3)]
  have c := cThreePos z
  have e := setEnvelopeNonneg a.sel (by unfold sizeRate;positivity : 0 < sizeRate z)
  have b : 0 ≤ siteBudget z := by
    have y := z.base.read.2
    have i := a.sel.score
    unfold siteBudget;positivity
  refine le_trans (le_of_eq ?_) (algebra a.tangent.1.le d
    (by unfold unitCost;positivity) e b s (by positivity) (by positivity) l j)
  unfold allowance slope offset budget
  field_simp
  ring
