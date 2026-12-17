module

public import PermExit1P2.TinyLayer
public import PermExit1P2.LayerIteration

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}
open Filter
open scoped Topology

variable {n s : ℕ} {a : ℝ}

theorem tinyRatio (p : (1:ℝ) ≤ n) (w : prefixRoom n 3 sam) (hs : window n s)
    (big : 160 ≤ √(n:ℝ)) :
    (1+(n:ℝ)^(-2:ℤ))*layerRatio n s 2/layerRatio n (s+smallSpan n) 2 ≤ 1+160/√n := by
  have pn : (0:ℝ) < n := by linarith
  have ps : 0 < √(n:ℝ) := by positivity
  have v := Real.sq_sqrt pn.le
  have y := (spanBounds p).2.1
  let x := 16/√(n:ℝ)
  have f : 0 ≤ x := by unfold x;positivity
  have b : 8*(smallSpan n:ℝ)/n ≤ x := by
    apply (div_le_div_iff₀ pn ps).mpr
    linarith only [mul_le_mul_of_nonneg_right y ps.le,v]
  have d : (n:ℝ)^(-2:ℤ) ≤ x := by
    rw [zpow_neg,zpow_ofNat,← one_div]
    apply (div_le_div_iff₀ (by positivity) ps).mpr
    nlinarith [sq_nonneg ((n:ℝ)-1)]
  have h := tinyRoom p w hs
  rw [mul_div_assoc]
  apply (mul_le_mul (add_le_add le_rfl d)
    (Iteration.pairBound pn _ b h.1 h.2.1) (by unfold layerRatio;positivity) (by positivity)).trans
  rw [← pow_succ']
  have g : 2*(↑(5:ℕ):ℝ)*x = 160/√n := by unfold x;push_cast;ring
  exact (Iteration.nearPower f _ (g.trans_le ((div_le_one ps).mpr big))).trans_eq (by rw [g])

def tinyConstants (a : ℝ) : TinyConstants := ⟨160,4+161/a,a⟩

theorem tinyUniform (ha : 0 < a) (hu : a ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ f : TinyScale n, f.constants = tinyConstants a := by
  have nat := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop 4,prefixEventually 3 (show 0 < sam by linarith [samHalfRange.1]),
    (Real.tendsto_sqrt_atTop.comp nat).eventually (eventually_ge_atTop 160),
    (Real.tendsto_log_atTop.comp nat).eventually (eventually_ge_atTop 1)] with n hn w g l
  change 160 ≤ √(n:ℝ) at g
  change 1 ≤ log n at l
  have p : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨h,y,b⟩ := spanBounds p
  have v := prefixSmall w
  norm_num at v
  have u : smallSpan n+2 ≤ n := by
    have z : 0 ≤ power n 3 4 := by unfold power;positivity
    exact_mod_cast (show (smallSpan n:ℝ)+2 ≤ n by
      linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) n) (show sam ≤ 1 by linarith [samHalfRange.2])])
  refine ⟨⟨⟨by omega,h,u⟩,fun s hs => (tinyRoom p w hs).2.2,tinyLoss hn (by omega),
    tinyConstants a,⟨by norm_num [tinyConstants],fun _ hs => tinyRatio p w hs g⟩,
    ⟨ha,hu,show 0 < 4+161/a by positivity,?_⟩⟩,rfl⟩
  change _ + (160*√(n:ℝ)+1)/a ≤ (4+161/a)*√(n:ℝ)*log n
  have pn : (0:ℝ) < n := by linarith
  have r : log (2*n) ≤ 2*log n := by
    rw [Real.log_mul (by norm_num) pn.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have m := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) (smallSpan n))
  have o := mul_le_mul_of_nonneg_right y (by linarith : 0 ≤ log n)
  have z := mul_le_mul_of_nonneg_left l (Real.sqrt_nonneg (n:ℝ))
  field_simp
  linarith only [mul_le_mul_of_nonneg_right m ha.le,mul_le_mul_of_nonneg_right o ha.le,g,z]

