module

public import PermExit1.BridgeScale
public import PermExit1.F2
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Bridge

variable {K : Type*} [Field K] {n j : ℕ}

def ratioWeight (N j m u : ℕ) : ℚ := N.choose j / (m.choose u : ℚ)

theorem ratioStep {N j m u h f : ℕ} (e : N+h=m ∧ j+f=u) (hn : j<N) (hm : u<m) :
    ratioWeight N (j+1) m (u+1) = ratioWeight N j m u *
      ((1-((h:ℚ)-f)/(m-u:ℚ))/(1-(f:ℚ)/(u+1:ℚ))) := by
  have step (a b : ℕ) (hab : b<a) :
      (a.choose (b+1) : ℚ) = a.choose b * ((a:ℚ)-b) / (b+1:ℚ) := by
    rw [eq_div_iff (by positivity), ← Nat.cast_sub hab.le]
    exact_mod_cast Nat.choose_succ_right_eq a b
  unfold ratioWeight
  rw [step _ _ hn, step _ _ hm]
  obtain ⟨rfl,rfl⟩ := e
  push_cast
  have hp : (j : ℚ) + f < N + (h : ℚ) := by exact_mod_cast hm
  have ha := Nat.choose_pos hm.le
  have hh : ((N+h).choose (j+f) : ℚ) ≠ 0 := by positivity
  have hz := sub_ne_zero.mpr hp.ne'
  have hden : (1:ℚ) - f / ((j:ℚ)+f+1) = (j+1:ℚ)/(j+f+1:ℚ) := by
    field_simp
    ring
  rw [hden]
  field_simp
  ring

theorem patternRatio (m u D h f N j : ℕ) (e : N+h=m ∧ j+f=u)
    (ok : f≤h ∧ j+D≤N ∧ u+D≤m) :
    ratioWeight N (j+D) m (u+D) / ratioWeight N j m u =
      ∏ a ∈ Finset.range D, ((1-((h:ℚ)-f)/(m-u-a:ℚ))/(1-(f:ℚ)/(u+1+a:ℚ))) := by
  have hn := Nat.choose_pos (by omega : j≤N)
  have hm := Nat.choose_pos (by omega : u≤m)
  have hx : ratioWeight N j m u ≠ 0 := by unfold ratioWeight; positivity
  rw [div_eq_iff hx, mul_comm]
  induction D with
  | zero => simp
  | succ D ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih (by omega), ← Nat.add_assoc, ← Nat.add_assoc,
      ratioStep (h := h) (f := f) (by omega) (by omega) (by omega)]
    push_cast
    ring_nf

def etaZ : ℚ :=
  min (1/(16^3*4*1000*2000*6*6:ℚ))
    (min ((4985/(10000*16:ℚ))^5/120) (1/(16000*16:ℚ)^5/480)) / 2

theorem chooseGap (n : ℕ) (hn : 5 ≤ n) (d : ℕ) (hd : d ∈ ({3,5} : Finset ℕ)) :
    ((n+d-1).choose d : ℚ) - (n.choose d : ℚ) ≤ 2*(n:ℚ)^(d-1) := by
  have h1 := congrArg (Nat.cast : ℕ → ℚ) (Nat.ascFactorial_eq_factorial_mul_choose' n d)
  have h2 := congrArg (Nat.cast : ℕ → ℚ) (Nat.descFactorial_eq_factorial_mul_choose n d)
  have hh : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl <;>
    norm_num [Nat.ascFactorial, Nat.descFactorial, Nat.factorial, Nat.cast_sub (by omega : 4 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 1 ≤ n)] at h1 h2 ⊢
  · nlinarith
  · have := pow_le_pow_right₀ hh (by decide : 2 ≤ 4)
    nlinarith

theorem rationalZ : 0 < etaZ ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, 64000*16 ≤ n ∧
    ∀ d ∈ ({3,5} : Finset ℕ), ((n+d-1).choose d : ℚ) - (n.choose d : ℚ) ≤ etaZ*(n:ℚ)^d := by
  have he : 0 < etaZ := by unfold etaZ; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (2/etaZ)
  refine ⟨he, max N (64000*16), by omega, fun n hn ↦ ⟨by omega, ?_⟩⟩
  intro d hd
  have hd' : 1 ≤ d := by simp at hd; omega
  have h : (2:ℚ) ≤ etaZ*n := by
    rw [mul_comm, ← div_le_iff₀ he]
    exact hN.le.trans (by exact_mod_cast (show N ≤ n by omega))
  refine (chooseGap n (by omega) d hd).trans ?_
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℚ)^(d-1))).trans_eq ?_
  rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hd']

end PermExit1.F3
