module

public import PermExit1P1.Moments
public import PermExit1P1.Bernoulli

@[expose] public section

open Finset Real
noncomputable section
namespace Perm86.P1.Hypergeom

def upper (N h k : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  if x ≤ (i:ℝ) - k*((h:ℝ)/N) then 1 else 0

def deviation (N h k : ℕ) (x : ℝ) : ℝ :=
  meanHG N h k (fun i => if x ≤ |(i:ℝ) - k*((h:ℝ)/N)| then 1 else 0)

theorem mass_nonneg (N h k i : ℕ) : 0 ≤ mass N h k i := by
  unfold mass
  positivity

theorem upperBound {N h k : ℕ} (hn : 0 < N) (hh : h ≤ N) (hk : k ≤ N) (hk' : 0 < k)
    {x : ℝ} (hx : 0 < x) :
    meanHG N h k (upper N h k x) ≤ exp (-2*x^2/k) := by
  let p := (h:ℝ)/N
  let t := 4*x/k
  have ht : 0 ≤ t := by unfold t; positivity
  have hp : p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold p; positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hh)⟩
  have hv : 0 ≤ exp t - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr ht)
  have e := mgfBound hn hh hk hv
  rw [show 1 + p * (exp t - 1) = bern p t by unfold bern; ring] at e
  rw [← mul_le_mul_iff_left₀ (exp_pos (t*(x+k*p)))]
  calc
    _ ≤ meanHG N h k (fun i => (1 + (exp t - 1))^i) := by
      unfold meanHG
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      dsimp only
      rw [mul_assoc, add_sub_cancel, ← exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (mass_nonneg ..)
      unfold upper
      split
      · rename_i hi
        rw [one_mul, exp_le_exp, mul_comm (i:ℝ)]
        exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp hi) ht
      · rw [zero_mul]
        exact (exp_pos _).le
    _ ≤ (bern p t)^k := e
    _ ≤ _ := by
      rw [← exp_log (bernPos hp t), ← exp_nat_mul, ← exp_add, exp_le_exp]
      refine (mul_le_mul_of_nonneg_left (hoeffding hp ht) (Nat.cast_nonneg k)).trans ?_
      unfold t
      have hkp : (0:ℝ) < k := by positivity
      field_simp
      exact le_of_eq (by ring)

theorem complement {N h k : ℕ} (hh : h ≤ N) (f : ℕ → ℝ) :
    meanHG N (N-h) k f = meanHG N h k (fun i => f (k-i)) := by
  unfold meanHG
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have h' := mem_range_succ_iff.mp hi
  simp [mass, Nat.sub_sub_self hh, Nat.sub_sub_self h', mul_comm]

theorem splitTail {N h k : ℕ} (hn : 0 < N) (hh : h ≤ N) {x : ℝ} (hx : 0 < x) :
    deviation N h k x =
      meanHG N h k (upper N h k x) + meanHG N (N-h) k (upper N (N-h) k x) := by
  rw [complement hh]
  unfold deviation meanHG
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_add]
  congr 1
  unfold upper
  dsimp only
  rw [Nat.cast_sub (mem_range_succ_iff.mp hi), Nat.cast_sub hh,
    show (k:ℝ) - i - k*((N-h:ℝ)/N) = -((i:ℝ)-k*((h:ℝ)/N)) by
      have : (0:ℝ) < N := by positivity
      field_simp
      ring]
  simp only [le_abs]
  split_ifs <;> grind

theorem zeroTail (N h : ℕ) {x : ℝ} (hx : 0 < x) : deviation N h 0 x = 0 := by
  simp [deviation, meanHG, not_le.mpr hx]

theorem hypergeomTail_strong {N h k : ℕ} (hn : 0 < N) (hh : h ≤ N) (hk : k ≤ N)
    {x : ℝ} (hx : 0 < x) : deviation N h k x ≤ 2*exp (-2*x^2/k) := by
  rcases k.eq_zero_or_pos with rfl | hpos
  · rw [zeroTail N h hx]
    positivity
  rw [splitTail hn hh hx, two_mul]
  exact add_le_add (upperBound hn hh hk hpos hx)
    (upperBound hn (Nat.sub_le ..) hk hpos hx)

theorem hypergeomTail {N h k : ℕ} (hn : 0 < N) (hh : h ≤ N) (hk : k ≤ N)
    {x : ℝ} (hx : 0 < x) :
    (k = 0 → deviation N h k x = 0) ∧
    (0 < k → deviation N h k x ≤ 2*exp (-(x^2)/(2*k))) := by
  refine ⟨by rintro rfl; exact zeroTail N h hx, fun hpos => ?_⟩
  refine (hypergeomTail_strong hn hh hk hx).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  field_simp
  nlinarith [sq_nonneg x]

end Perm86.P1.Hypergeom
