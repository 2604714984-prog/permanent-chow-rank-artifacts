module

public import PermExit1P2.Mixing

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

def mixBottom (θ V z : ℝ) := (1-θ)*(V-z)
def mixTop (m u : ℝ) (b : ℕ) (y pureTop : ℝ) := ((u+b)/m)*(y-pureTop)

theorem positiveNodeCosts {m u ε V γ P : ℝ} {b L : ℕ} {y z T : ℕ → ℝ}
    (h : DirectionData m u ε b L y z V γ T) (a : ReadBand m u ε b y z)
    (projection : z 0 ≤ V) (room : u+b ≤ m)
    (pure : y 0-(V-z 0)*(1-u/m)/(u/m)-b*ε ≤ P) :
    let d := y 0-z 0
    let E := errorCap m u ε b y z
    max (-d) 0 ≤ 3*E ∧ |(y b-z b)-d| ≤ 8*E ∧
    max (-d) 0+|(y b-z b)-d|+mixBottom (u/m) V (z 0)+mixTop m u b (y b) P ≤
      80*(max d 0+E) ∧
    -(1+3/(L:ℝ))*max d 0 - 60*E ≤ d-(V-z 0)/(u/m) ∧
    mixMean (u/m) (y b-y 0) (z b-z 0) =
      localGap m u y z b-localGap m u y z 0-b*(y b-z b)/m := by
  have e := a.basic
  obtain ⟨_,en,hn,hd⟩ := e
  refine ⟨hn,hd,?_,h.reverse a,?_⟩
  · let E := errorCap m u ε b y z
    let d := max (y 0-z 0) 0
    have hE : 0 ≤ E := en
    have hD : 0 ≤ d := le_max_right _ _
    have hl : (1:ℝ) ≤ L := by exact_mod_cast h.positive
    have ha : 1/(L:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hl
    have hg : γ ≤ 1 := h.excess.2.trans ((div_le_one (by linarith)).mpr (by linarith))
    have g : V-z 0 ≤ 3*d+19*E :=
      (h.telescoped a).trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hD) le_rfl)
    have ht : 1/(50*(L:ℝ)) ≤ 1/50 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hθ : 12/25 ≤ u/m := by linarith [(abs_le.mp h.near).1]
    have hp : 0 < u/m := by linarith
    have hm : mixBottom (u/m) V (z 0) ≤ V-z 0 :=
      mul_le_of_le_one_left (by linarith) (by linarith)
    have hu : (V-z 0)*(1-u/m)/(u/m) ≤ 2*(V-z 0) := by
      rw [div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left hθ (sub_nonneg.mpr projection),projection]
    obtain ⟨hy,_,hb⟩ := a.upper le_rfl
    have h₁ : y b-P ≤ 6*d+43*E := by
      change y b ≤ y 0+4*E at hy
      change (b:ℝ)*ε ≤ E at hb
      linarith
    have pos : 0 ≤ (u+b)/m := by
      have hx := (a.coeff 0 a.width).1
      have hm' := a.positive
      push_cast at hx
      exact div_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) b]) hm'.le
    have h₂ : mixTop m u b (y b) P ≤ 6*d+43*E :=
      (mul_le_mul_of_nonneg_left h₁ pos).trans
        (mul_le_of_le_one_left (by positivity) ((div_le_one a.positive).mpr room))
    change max (-(y 0-z 0)) 0 ≤ 3*E at hn
    change |(y b-z b)-(y 0-z 0)| ≤ 8*E at hd
    change _ ≤ 80*(d+E)
    linarith
  · simpa only [add_zero,localGap,Nat.cast_zero] using readIdentity m u b (y 0) (z 0) (y b) (z b) 0

theorem zeroNodeCosts {E d db reverse mix₀ mixB L : ℝ} (hE : 1 ≤ E) (hl : 0 < L)
    (h : |d| ≤ 1) (g : |db| ≤ 1) (r : -1 ≤ reverse) (a : mix₀ ≤ 1) (b : mixB ≤ 1) :
    max (-d) 0 ≤ 3*E ∧ |db-d| ≤ 8*E ∧
      max (-d) 0+|db-d|+mix₀+mixB ≤ 80*(max d 0+E) ∧
      -(1+3/L)*max d 0-60*E ≤ reverse := by
  rw [abs_le] at h g
  have hn : max (-d) 0 ≤ 1 := max_le (by linarith) (by norm_num)
  have hd : |db-d| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have he : 0 ≤ (1+3/L)*max d 0 := by positivity
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [le_max_right d 0]

theorem fourTransfer {d forward backward infimum cap n c : ℝ}
    (_hn : 0 < n) (hc : 1 ≤ cap) (hi : 0 < infimum)
    (large : 2*cap/n < infimum/16) (gap : c ≤ infimum/(16*cap))
    (disagree : infimum/3 ≤ forward+backward)
    (reverseCost : backward ≤ cap*(max d 0+1/n)) (bias : forward-backward ≤ d) :
    c ≤ d := by
  have hp : 0 < cap := by linarith
  by_cases hd : 0 ≤ d
  · rw [max_eq_left hd] at reverseCost
    apply gap.trans
    rw [div_le_iff₀ (by positivity)]
    simp only [div_eq_mul_inv] at large reverseCost
    linarith [mul_le_mul_of_nonneg_right hc hd]
  · rw [max_eq_right (le_of_not_ge hd)] at reverseCost
    simp only [div_eq_mul_inv] at large reverseCost
    linarith
