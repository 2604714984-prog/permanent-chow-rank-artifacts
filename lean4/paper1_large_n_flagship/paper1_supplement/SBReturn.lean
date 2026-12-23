import PermExit1P2.GApplication

/-! The scalar steps of Lemmas 38 and 41 precede any smallness test.
The last theorem exhibits the same output for the actual selected tree. -/

noncomputable section
namespace Paper1
open Perm86.P2 Perm86.P2.Ending Finset Real

theorem conditional_score {C X d b err joint : ℝ}
    (hc : 0 ≤ C) (hx : 0 ≤ X) (hb : 0 ≤ b) (hbd : b ≤ d) (hd : d < 1)
    (he : 0 ≤ err) (hj : joint ≤ C*X + err) :
    (joint + C*b)/(1-b) ≤ C*X + (err + C*(1+X)*d)/(1-d) := by
  have hp : 0 < 1-d := sub_pos.mpr hd
  have hq : 1-d ≤ 1-b := sub_le_sub_left hbd _
  have hz := hb.trans hbd
  calc
    _ ≤ (C*X + err + C*d)/(1-b) := div_le_div_of_nonneg_right
      (add_le_add hj (mul_le_mul_of_nonneg_left hbd hc)) (hp.le.trans hq)
    _ ≤ (C*X + err + C*d)/(1-d) := div_le_div_of_nonneg_left (by positivity) hp hq
    _ = _ := by field_simp ; ring

theorem return_from_scores {n y z A S next c a C X fee err residual : ℝ}
    (hn : 0 < n) (hnx : 0 ≤ next)
    (sel : a*S-A+next ≤ C*X+err)
    (ret : 2/n*(c+A-a*S-fee-residual) ≤ z-y) :
    2/n*(c-C*X-fee-(err+residual)) ≤ z-y := by
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [sel,hnx])
    (by positivity)) ret

universe u
open Ground
variable {n : ℕ} {K : Type u} [Field K] [CharZero K]
    {L : Parent K n} {n2 : 2 ≤ n}
    {A : LocalInput (bridge K n) L n2} {B : StrictMax A}

theorem chosen_return (hn : start.{u} ≤ n)
    (tree : ReadTree A B (chosen n hn).all.quad.sel.tree.config) :
    let a := chosen n hn
    let z := plan.{u}.end
    2/(n:ℝ)*(z.base.caps.bias-z.base.caps.read*z.span.excess-
      z.quadratic.cost*√z.span.ζ-(a.all.quad.sel.tree.selectionError+a.all.residual))
      ≤ density (A.image B.Y.Y)-density B.Y.Y := by
  obtain ⟨t,_,η,_,score,_,_,ret⟩ := selection hn tree
  have pos := (tree.chargesNonneg η t).2
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact return_from_scores (A:=tree.readTotal t η) (S:=tree.skipTotal t η)
    (a:=1+3/(plan.{u}.end.span.L:ℝ)) (next:=√(log n)*(t*tree.nextFee t η))
    hp (by positivity) score ret.2.2.2.2

end Paper1
