import PermExit1P2.Repin
import PermExit1P2.Scales

/-! Lemma 4. Use the library's binomial mass function and urn recursion.
Both two-sided deviation events include equality. The last two results
track sample sizes after a slot is fixed in Lemma 8. -/
noncomputable section
namespace Paper1.Sampling
open Real Finset Perm86.P2

/-- Multiply the centered Bernoulli generating functions, with a
constant offset for the exponential Markov bound. -/
theorem binomial_mgf (k : ℕ) (p t c : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (∑ i ∈ range (k+1), (k.choose i:ℝ) * p^i * (1-p)^(k-i) *
      exp (t * ((i:ℝ) - k*p) + c)) ≤ exp (k*t^2/8 + c) := by
  have h0 := hp.1
  have h1 := sub_nonneg.mpr hp.2
  have h := pow_le_pow_left₀ (by positivity) (twoPoint p t hp) k
  rw [← exp_nat_mul, show (k:ℝ) * (t^2/8) = k*t^2/8 by ring] at h
  rw [exp_add (↑k*t^2/8)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (exp_pos c).le)
  rw [add_pow, sum_mul]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul,
    show t * ((i:ℝ) - k*p) + c =
        i * (t * (1-p)) + (↑(k-i) : ℝ) * (t * (0-p)) + c by
      rw [Nat.cast_sub hi']; ring, exp_add, exp_add]
  ring

theorem independent_tail (k : ℕ) (hk : 0 < k) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (z : ℝ) (hz : 0 ≤ z) :
    binEvent k p (fun i => z ≤ |(i:ℝ) - k*p|) ≤ 2*exp (-2*z^2/k) := by
  let t := 4*z/k
  have ht : 0 ≤ t := by unfold t; positivity
  have a := binomial_mgf k p t (-t*z) hp
  have b := binomial_mgf k p (-t) (-t*z) hp
  have e : k*t^2/8 + -t*z = -2*z^2/k := by unfold t; field_simp; ring
  rw [e] at a
  rw [neg_sq, e] at b
  rw [two_mul]
  refine le_trans ?_ (add_le_add a b)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h0 := hp.1
  have h1 := sub_nonneg.mpr hp.2
  rw [← mul_add]
  split
  next hi =>
    apply le_mul_of_one_le_right (by positivity)
    rcases le_abs.mp hi with hpos | hneg
    · apply le_add_of_le_of_nonneg _ (exp_pos _).le
      rw [one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left hpos ht]
    · apply le_add_of_nonneg_of_le (exp_pos _).le
      rw [one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left hneg ht]
  next => positivity

/-- At zero the indicator is constant. The zero-parameter moment bound
suffices, including for monochromatic urns. -/
theorem without_replacement_tail (N h k : ℕ) (hh : h ≤ N) (hk : 0 < k) (hN : k ≤ N)
    (z : ℝ) (hz : 0 ≤ z) : deviation N h k z ≤ 2*exp (-2*z^2/k) := by
  rcases hz.eq_or_lt with e | pos
  · subst z
    have a := urn_mgf k h (N-h) (by omega) 0 0
    have b : urn k h (N-h) (fun _ => 1) ≤ 1 := by simpa using a
    simpa [deviation, hyperMean, abs_nonneg] using b.trans (show (1:ℝ) ≤ 2 by norm_num)
  · exact (hypergeomStrong N h k (by omega) hh hN z pos).2 hk

/-- Both children of an interior layer have enough room for the
repinning estimate in Lemma 8, even at the exact central layer. -/
theorem pinned_sizes {m v w M : ℕ} (hv : 0 < v) (hu : v+1 < m)
    (child : w = v ∨ w = v-1) (room : adjacentSize m v + 2 ≤ M) :
    0 < adjacentSize (m-1) w ∧ adjacentSize (m-1) w ≤ adjacentSize m v + 1 ∧
      adjacentSize (m-1) w + 1 ≤ M := by
  unfold adjacentSize at *
  split_ifs at * <;> omega

theorem pinned_mean {K : Type*} [Field K] {n m v w M : ℕ}
    (L : Parent K n) (R : Finset (Fin n)) (hm : m+R.card=n)
    (hv : 0 < v) (hu : v+1 < m) (child : w = v ∨ w = v-1)
    (room : adjacentSize m v + 2 ≤ M) (hM : M ≤ m) (i : Fin n) (hi : i ∉ R) :
    let q := adjacentSize (m-1) w
    defectMean L (insert i R) q/q ≤ m*totalMean L R M/(M*((M:ℝ)-1)) := by
  obtain ⟨hq,_,hs⟩ := pinned_sizes hv hu child room
  exact (repin L R m M _ hm hq hs hM).2.2.2.1 i hi

end Paper1.Sampling
