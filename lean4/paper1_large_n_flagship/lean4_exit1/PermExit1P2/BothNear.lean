module

public import PermExit1P2.SlopeNear

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

namespace Ratio

theorem both {m n u h T : ℕ} (hn : (1:ℝ) ≤ n) (hm : (n:ℝ)/2 ≤ m) (hm' : m ≤ n)
    (hu : (n:ℝ)/4 ≤ u) (hv : (n:ℝ)/4 ≤ (m:ℝ)-u) (ht : (n:ℝ) ≤ (m:ℝ)+T)
    (hr : 8*(2+(h:ℝ)+T) ≤ n) :
    let θ := (u:ℝ)/m
    let x := h*θ
    let f := patternRatio m u h
    |f x-1| ≤ 1152*h/(n:ℝ)^2 ∧
    |n*deriv f x*θ*(1-θ)-2| ≤ 2784*(2+(h:ℝ)+T)/n := by
  let a := (m:ℝ)-u
  let b := (u:ℝ)+1
  let θ := (u:ℝ)/m
  let x := h*θ
  let F := factor a b h
  let G := factor (a-1) (b+1) h
  have pn : (0:ℝ) < n := by linarith
  have pm : (0:ℝ) < m := by linarith
  have le : (m:ℝ) ≤ n := by exact_mod_cast hm'
  have ph := Nat.cast_nonneg (α:=ℝ) h
  have Pt := Nat.cast_nonneg (α:=ℝ) T
  have hx : x ≤ h := mul_le_of_le_one_right ph ((div_le_one pm).mpr (by linarith))
  have f := firstFactor hn hm le hu hv ph (by linarith) (le_refl 0) (by norm_num)
  have g := firstFactor hn hm le hu hv ph (by linarith) zero_le_one le_rfl
  have r := scaledSlope hn hm le hu hv ph ht hr (le_refl 0) (by norm_num)
  have s := scaledSlope hn hm le hu hv ph ht hr zero_le_one le_rfl
  simp only [sub_zero,add_zero] at f r
  have he : patternRatio m u h = fun y => F y*G y := by
    funext y
    simp [patternRatio,prod_range_succ,F,G,factor,a,b,div_mul_div_comm]
  have fa : (h:ℝ) < a := by unfold a;linarith
  have fb : (h:ℝ) < b := by unfold b;linarith
  have ga : (h:ℝ) < a-1 := by unfold a;linarith
  have gb : (h:ℝ) < b+1 := by unfold b;linarith
  have hd : deriv (fun y => F y*G y) x =
      slopeAt a b h x*G x+F x*slopeAt (a-1) (b+1) h x :=
    ((ratioSlope fa fb ph hx).mul (ratioSlope ga gb ph hx)).deriv
  have f₁ : |F x-1| ≤ 384*h/(n:ℝ)^2 := f.1
  have g₁ : |G x-1| ≤ 384*h/(n:ℝ)^2 := g.1
  have d := prodNear f₁ g₁ g.2
  have y := prodNear r g₁ g.2
  have z := prodNear s f₁ f.2
  let A := n*slopeAt a b h x*θ*(1-θ)*G x-1
  let B := n*slopeAt (a-1) (b+1) h x*θ*(1-θ)*F x-1
  have step : |A+B| ≤ 2*(2*(504*(2+(h:ℝ)+T)/n)+384*h/(n:ℝ)^2) :=
    (abs_add_le _ _).trans ((add_le_add y z).trans_eq (by ring))
  have w : (h:ℝ)/(n:ℝ)^2 ≤ (2+(h:ℝ)+T)/n :=
    div_le_div₀ (by positivity) (by linarith) pn (by nlinarith)
  dsimp only
  rw [he]
  refine ⟨d.trans_eq (by ring),?_⟩
  change |n*deriv (fun y => F y*G y) x*θ*(1-θ)-2| ≤ _
  rw [hd,show n*(slopeAt a b h x*G x+F x*slopeAt (a-1) (b+1) h x)*θ*(1-θ)-2=A+B by
    unfold A B;ring]
  apply step.trans
  simp only [div_eq_mul_inv] at w ⊢
  linarith only [w]

