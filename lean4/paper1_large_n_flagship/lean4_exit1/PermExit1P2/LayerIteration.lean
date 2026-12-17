module

public import PermExit1P2.LayerFactor

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}
open Filter
open scoped Topology

namespace Iteration
variable {n s q : ℕ} {x : ℝ}

theorem chain (p : (0:ℝ) < n) (px : 0 ≤ x) (hx : 16*(q:ℝ)/n ≤ x)
    (lo : (n:ℝ)/8 ≤ s) (hi : (s:ℝ)+2*q+n/8 ≤ n) :
    layerRatio n s 2 ^ q / layerRatio n s (2*q) ≤ (1+x)^(4*q) := by
  induction q with
  | zero =>
    rw [mul_zero,mul_zero,base (by exact_mod_cast (show (s:ℝ) ≤ n by linarith))]
    simp
  | succ q ih =>
    rw [Nat.cast_succ] at hi hx
    have h : s+2*(q+1) ≤ n := by
      exact_mod_cast (show (s:ℝ)+2*(q+1) ≤ n by linarith)
    have u := ih (le_trans (by gcongr;linarith) hx) (by linarith)
    have f := pairBound (s:=s) (h:=2*q) p x (by
      apply le_trans _ hx;push_cast;exact div_le_div_of_nonneg_right (by linarith) p.le) lo (by push_cast;linarith)
    have e : layerRatio n s (2*(q+1)) =
        layerRatio n s (2*q) * layerRatio n (s+2*q) 2 := by
      have a := Nat.choose_pos (show s+2*q ≤ n by omega)
      unfold layerRatio
      rw [show s+2*(q+1)=s+2*q+2 by omega]
      field_simp
    rw [e,pow_succ,mul_div_mul_comm,mul_add 4,mul_one,pow_add]
    exact mul_le_mul u f (div_nonneg (pos (by omega)).le (pos (by omega)).le) (by positivity)

theorem iterate (p : (1:ℝ) ≤ n) (px : 1/(n:ℝ) ≤ x) (hx : 16*(q:ℝ)/n ≤ x)
    (xm : 10*(q:ℝ)*x ≤ 1) (lo : (n:ℝ)/8 ≤ s) (hi : (s:ℝ)+2*q+n/8 ≤ n) :
    (1+(n:ℝ)^(-2:ℤ))^(q-1)*layerRatio n s 2^q/layerRatio n s (2*q) ≤ 1+10*q*x := by
  have pn : (0:ℝ) < n := by linarith
  have h : 0 ≤ x := le_trans (by positivity) px
  have a : (n:ℝ)^(-2:ℤ) ≤ x := by
    rw [zpow_neg,zpow_ofNat,← one_div]
    exact le_trans (one_div_le_one_div_of_le pn (by nlinarith)) px
  rw [mul_div_assoc]
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl a) (q-1))
    (chain pn h hx lo hi) (by unfold layerRatio;positivity) (by positivity)).trans
  rw [← pow_add]
  apply (pow_le_pow_right₀ (show 1 ≤ 1+x by linarith) (show q-1+4*q ≤ 5*q by omega)).trans
  have e : 2*(↑(5*q:ℕ):ℝ)*x = 10*q*x := by push_cast;ring
  exact (nearPower h _ (e.trans_le xm)).trans_eq (by rw [e])

def price (q : ℕ) := 10*(q:ℝ)*(16*q+1)

theorem highRatio (q : ℕ) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ s, window n s →
    s+2*q ≤ n ∧ 0 < price q ∧
      (1+(n:ℝ)^(-2:ℤ))^(q-1)*layerRatio n s 2^q/layerRatio n s (2*q) ≤ 1+price q/n := by
  filter_upwards [eventually_ge_atTop 1,prefixEventually (2*q) (show (0:ℝ)<1 by norm_num),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (price q))]
    with n hn v z s hs
  obtain ⟨a,b⟩ := abs_le.mp hs
  have h := prefixSmall v
  push_cast at h
  have y : 0 ≤ power n 19 20 := by unfold power;positivity
  have t : 0 ≤ power n 3 4 := by unfold power;positivity
  have p : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pn : (0:ℝ) < n := by linarith
  have g := Nat.cast_nonneg (α:=ℝ) q
  refine ⟨by exact_mod_cast (show (s:ℝ)+2*q ≤ n by linarith),by unfold price;positivity,?_⟩
  unfold price at z ⊢
  rw [mul_div_assoc (10*(q:ℝ))]
  exact iterate (s:=s) (q:=q) (x:=(16*(q:ℝ)+1)/n) p
    (div_le_div_of_nonneg_right (by linarith) pn.le) (div_le_div_of_nonneg_right (by linarith) pn.le)
    (by rw [← mul_div_assoc];exact (div_le_one pn).mpr z) (by linarith) (by linarith)

