module

public import PermExit1P2.ReturnScale

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

theorem boundedDeviation {N h k n m : ℕ} (hn : 0 < n) (hN : 0 < N)
    (hh : h ≤ N) (hk : k ≤ N) (hm : k ≤ m) :
    deviation N h k (power n 2 3) ≤ 2*exp (-2*power n 4 3/m) := by
  have hp : 0 < (n:ℝ) := by positivity
  obtain ⟨a,b⟩ := hypergeomStrong N h k hN hh hk (power n 2 3) (by unfold power;positivity)
  by_cases e : k=0
  · rw [a e];positivity
  have hk' : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero e
  apply (b (Nat.pos_of_ne_zero e)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  have u : power n 2 3^2 = power n 4 3 := by
    unfold power
    rw [sq,← Real.rpow_add hp]
    norm_num
  rw [u,neg_mul,neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by unfold power; positivity) hk' (by exact_mod_cast hm)

theorem fixedReadUnion {n s T M : ℕ} (hn : 0 < n) (hs : s ≤ n) (ht : T ≤ n)
    {α : Type} (leaves : Finset α) (p : α → ℝ) (hp : ∀ v ∈ leaves, 0 ≤ p v)
    (mass : ∑ v ∈ leaves, p v = 1) (m u h : α → ℕ)
    (sizes : ∀ v ∈ leaves, 0 < m v ∧ u v ≤ m v ∧ h v ≤ m v ∧ h v ≤ M) :
    (∑ i ∈ range T, deviation n s (i+1) (power n 2 3)) +
    (∑ v ∈ leaves, p v * deviation (m v) (u v) (h v) (power n 2 3)) ≤ tailCap n T M := by
  let C := 2*exp (-2*power n 4 3/(max T M:ℕ))
  have a : ∑ i ∈ range T, deviation n s (i+1) (power n 2 3) ≤ ∑ _i ∈ range T, C := by
    refine sum_le_sum fun i hi => ?_
    have e : i+1 ≤ T := mem_range.mp hi
    exact boundedDeviation hn hn hs (e.trans ht) (e.trans (le_max_left _ _))
  have b : ∑ v ∈ leaves, p v * deviation (m v) (u v) (h v) (power n 2 3) ≤
      ∑ v ∈ leaves, p v * C := by
    refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hp v hv)
    obtain ⟨hm,hu,hj,hM⟩ := sizes v hv
    exact boundedDeviation hn hm hu hj (hM.trans (le_max_right _ _))
  rw [← sum_mul,mass,one_mul] at b
  rw [sum_const,card_range,nsmul_eq_mul] at a
  refine (add_le_add a b).trans_eq ?_
  unfold C tailCap
  ring

/-- 先控制全部确定读长的并，再代入依样本而变的末长。 -/
theorem randomIndexUnion {α : Type} (S : Finset α) (p : α → ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (bad : ℕ → α → Prop) [∀ i, DecidablePred (bad i)]
    (τ : α → ℕ) (T : ℕ) (ht : ∀ x ∈ S, τ x ≤ T) (hz : ∀ x ∈ S, ¬ bad 0 x) :
    (∑ x ∈ S, if bad (τ x) x then p x else 0) ≤
      ∑ i ∈ range T, ∑ x ∈ S, if bad (i+1) x then p x else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  have h : ∀ i ∈ range T, 0 ≤ if bad (i+1) x then p x else 0 := by
    intros; split <;> simp [hp x hx]
  split
  next hb =>
    have ha := ht x hx
    have hn : τ x ≠ 0 := fun e => hz x hx (e ▸ hb)
    have hi : τ x-1 ∈ range T := mem_range.mpr (by omega)
    have g := single_le_sum h hi
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ τ x),ite_eq_left hb] at g
  next => exact sum_nonneg h
