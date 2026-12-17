module

public import PermExit1P2.FactorNear

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

namespace Ratio

theorem scaledSlope {m n u h q T : ℝ} (hn : 1 ≤ n) (_hm : n/2 ≤ m) (hm' : m ≤ n)
    (hu : n/4 ≤ u) (hv : n/4 ≤ m-u) (hh : 0 ≤ h) (ht : n ≤ m+T)
    (hr : 8*(2+h+T) ≤ n) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let a := m-u-q
    let b := u+1+q
    let θ := u/m
    |n*slopeAt a b h (h*θ)*θ*(1-θ)-1| ≤ 504*(2+h+T)/n := by
  let a := m-u-q
  let b := u+1+q
  let x := h*(u/m)
  let r := 2+h+T
  have pn : 0 < n := by linarith
  have pm : 0 < m := by linarith
  have mu : n/8 ≤ m := by linarith
  have tr : 0 ≤ T := by linarith
  have hx : x ≤ h := mul_le_of_le_one_right hh ((div_le_one pm).mpr (by linarith))
  have hx' : 0 ≤ x := mul_nonneg hh (div_nonneg (by linarith) pm.le)
  have ap : n/8 ≤ a := by unfold a;linarith
  have bp : n/8 ≤ b := by unfold b;linarith
  have xp : n/8 ≤ b-x := by unfold b;linarith
  have hp : 0 < a := by linarith
  have hq₁ : 0 < b-x := by linarith
  have hq₂ : 0 < b := by linarith
  have v₁ : |n-m| ≤ r := by unfold r;rw [abs_le];constructor <;> linarith
  have v₂ : |(m-u)-a| ≤ r := by unfold r a;rw [abs_le];constructor <;> linarith
  have v₃ : |u-b| ≤ r := by unfold r b;rw [abs_le];constructor <;> linarith
  have v₄ : |a+b-h-m| ≤ r := by unfold r a b;rw [abs_le];constructor <;> linarith
  have v₅ : |b-(b-x)| ≤ r := by unfold r;rw [abs_le];constructor <;> linarith
  have g₁ := fractionNear pn mu v₁
  have g₂ := prodNear g₁ (fractionNear pn ap v₂) (fractionSmall pn ap hr v₂)
  have g₃ := prodNear g₂ (fractionNear pn bp v₃) (fractionSmall pn bp hr v₃)
  have g₄ := prodNear g₃ (fractionNear pn mu v₄) (fractionSmall pn mu hr v₄)
  have g₅ := prodNear g₄ (fractionNear pn xp v₅) (fractionSmall pn xp hr v₅)
  have g := prodNear g₅ (fractionNear pn xp v₅) (fractionSmall pn xp hr v₅)
  have id : n*slopeAt a b h x*(u/m)*(1-u/m) =
      n/m*((m-u)/a)*(u/b)*((a+b-h)/m)*(b/(b-x))*(b/(b-x)) := by
    unfold slopeAt
    field_simp

  change |n*slopeAt a b h x*(u/m)*(1-u/m)-1| ≤ _
  rw [id]
  exact g.trans_eq (by unfold r;ring)

