module

public import PermExit1P2.Live
public import PermExit1P2.Condition

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

variable {n : ℕ} {src : P2NumericInterface} {e : EndPlan src}

theorem TreeScale.smallRate (r : TreeScale n e) : r.rates.ρ < 1/4 := by
  have h := r.rateRange.2
  obtain ⟨h₁,_,h₂,h₃,_⟩ := r.order
  nlinarith

theorem TreeScale.reserveSpan (r : TreeScale n e) {s l z b : ℕ}
    (hs : window n s) (hl : l ≤ r.T) (hz : z ≤ l) (hb : b ≤ e.span.L+3) :
    12*r.rates.reserve n ≤ n ∧ 2*l < n ∧ z < s ∧
      2*(s-z)+2*b+4 ≤ n-l+r.rates.reserve n ∧
      n-l+4 ≤ 2*(s-z)+r.rates.reserve n := by
  have ht : 2*r.T < n := r.time.1
  have hp := r.rateRange.1
  have ha := Nat.floor_le (show 0 ≤ r.rates.ρ*n/3 by positivity)
  have hu : (12:ℝ)*r.rates.reserve n ≤ n := by
    unfold RaisedRates.reserve
    linarith [mul_le_mul_of_nonneg_right r.smallRate.le (Nat.cast_nonneg (α:=ℝ) n)]
  have hw : 8*power n 3 4+24+r.T+2*((e.span.L:ℝ)+3) < (r.rates.reserve n:ℝ)-1 :=
    r.reserve.2.2.1
  obtain ⟨a,d⟩ := abs_le.mp hs
  have l₀ : (l:ℝ) ≤ r.T := by exact_mod_cast hl
  have b₀ : (b:ℝ) ≤ (e.span.L:ℝ)+3 := by exact_mod_cast hb
  have k : 12*r.rates.reserve n ≤ n := by exact_mod_cast hu
  have za : (z:ℝ) ≤ l := by exact_mod_cast hz
  have x : 2*s+2*b+4+l ≤ n+r.rates.reserve n+2*z := by
    have g : 2*(s:ℝ)+2*b+4+l ≤ (n:ℝ)+r.rates.reserve n+2*z := by
      linarith [Nat.cast_nonneg (α:=ℝ) z]
    exact_mod_cast g
  have y : n+4+2*z ≤ 2*s+r.rates.reserve n+l := by
    have g : (n:ℝ)+4+2*z ≤ 2*(s:ℝ)+r.rates.reserve n+l := by
      linarith [Nat.cast_nonneg (α:=ℝ) e.span.L]
    exact_mod_cast g
  omega

def StepRoom (n m u b k : ℕ) : Prop :=
  0 < u ∧ u+b < m ∧ (n:ℝ)/2 ≤ m ∧ ∀ j < b,
  (m:ℝ)/3 ≤ (u:ℝ)+j ∧ (m:ℝ)/3 ≤ (m:ℝ)-u-j-1 ∧
    ∀ v : ℕ, u+j ≤ v+1 → v ≤ u+j →
      0 < adjacentSize (m-1) v ∧ adjacentSize (m-1) v + 1 ≤ k

theorem TreeScale.stepRoom (r : TreeScale n e) {s l z b : ℕ}
    (hs : window n s) (hl : l ≤ r.T) (hz : z ≤ l) (hb : b ≤ e.span.L+3) :
    StepRoom n (n-l) (s-z) b (r.rates.reserve n) := by
  obtain ⟨a,c,d,f,g⟩ := r.reserveSpan hs hl hz hb
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show n ≤ (n-l)*2 by omega)
  · intro j hj
    refine ⟨?_,?_,?_⟩
    · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
      exact_mod_cast (show n-l ≤ (s-z+j)*3 by omega)
    · have hh : 3*((↑(s-z):ℝ)+j+1) ≤ 2*(↑(n-l):ℝ) := by
        exact_mod_cast (show 3*(s-z+j+1) ≤ 2*(n-l) by omega)
      linarith
    · intro v h₁ h₂
      unfold adjacentSize
      split <;> omega

universe u
variable {K : Type u} [Field K] {s : ℕ}

theorem Flow.reachedTime (w : Flow K n s) (initial : w.root.clock=0 ∧ w.root.R.card+w.root.skips.card ≤ 0) {t : ℕ} {v} (h : w.reached t v) :
    v.clock=t ∧ v.R.card+v.skips.card ≤ t := by
  induction t generalizing v with
  | zero => rw [reached] at h; subst v;exact initial
  | succ t ih =>
    obtain ⟨z,a,hz,rfl⟩ := h
    obtain ⟨hc,hs⟩ := ih hz
    unfold child Cursor.next
    split
    · exact ⟨congrArg Nat.succ hc,hs.trans (Nat.le_succ _)⟩
    · next i _ =>
        exact ⟨congrArg Nat.succ hc,by simp only [Cursor.skip];have := card_insert_le i z.skips;omega⟩
    · next i _ =>
        exact ⟨congrArg Nat.succ hc,by simp only [Cursor.read];have := card_insert_le i z.R;omega⟩
