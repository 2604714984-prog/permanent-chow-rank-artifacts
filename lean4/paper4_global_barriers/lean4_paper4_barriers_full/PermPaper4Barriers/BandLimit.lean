module
public import PermPaper4Barriers.BandTheorem
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt

open Filter Topology Finset
namespace PermPaper4Barriers.Band
@[expose] public section

variable {n k a : ℕ}

theorem loss_zero (n : ℕ) : loss n 0 = 0 ∧ loss n 1 = 0 := by unfold loss; simp

theorem loss_step (h : k < n) :
    loss n (k+2) = loss n (k+1) + (n-1).choose k := by
  have e (i : ℕ) : (if i+2 ≤ k+2 then (n-1).choose i else 0) =
      (if i+2 ≤ k+1 then (n-1).choose i else 0) +
      (if i=k then (n-1).choose i else 0) := by split_ifs <;> omega
  unfold loss
  simp only [e,sum_add_distrib,sum_ite_eq',mem_range,h,ite_true]

theorem choose_toward {i j m : ℕ} (hi : i ≤ j) (hj : i+j ≤ m) : m.choose i ≤ m.choose j := by
  have aux (r : ℕ) (hr : i ≤ r) (hr' : r ≤ m/2) : m.choose i ≤ m.choose r := by
    induction r, hr using Nat.le_induction with
    | base => exact le_rfl
    | succ r _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : j ≤ m/2
  · exact aux j hi h
  rw [← Nat.choose_symm (show j ≤ m by omega)]
  exact aux _ (by omega) (by omega)

theorem balance {d : ℕ} (hk : d ≤ k) (hn : k+k ≤ n) :
    2 * loss n k ≤ loss n (k-d) + loss n (k+d) := by
  induction d with
  | zero => simp [two_mul]
  | succ d ih =>
    have e := ih (by omega)
    have eu := loss_step (k := k+d-1) (n := n) (by omega)
    rw [show k+d-1+2 = k+(d+1) by omega,show k+d-1+1 = k+d by omega] at eu
    by_cases he : k-d = 1
    · rw [he,(loss_zero n).2] at e
      omega
    have el := loss_step (k := k-d-2) (n := n) (by omega)
    rw [show k-d-2+2 = k-d by omega,show k-d-2+1 = k-(d+1) by omega] at el
    have := choose_toward (m := n-1) (i := k-d-2) (j := k+d-1) (by omega) (by omega)
    omega

theorem centered (hn : 1 ≤ n) (hk : k+k+a = n) :
    U n a + 2 * loss n k = 2^(n-1) := by
  apply le_antisymm
  · apply Nat.add_le_of_le_sub (by have := single hn hk; omega)
    apply Finset.sup_le
    intro i hi
    rw [mem_range] at hi
    have hw := split_window (k := i) (a := a) hn (by omega)
    by_cases he : i ≤ k
    · have h := balance (k := k) (d := k-i) (n := n) (by omega) (by omega)
      rw [show k-(k-i) = i by omega,show k+(k-i) = n-i-a by omega] at h
      omega
    have h := balance (k := k) (d := i-k) (n := n) (by omega) (by omega)
    rw [show k-(i-k) = n-i-a by omega,show k+(i-k) = i by omega] at h
    omega
  · rw [← single hn hk]
    exact Nat.add_le_add_right (le_sup (f := window n a) (mem_range.mpr (by omega))) _

theorem single_sqrt (hn : 12 ≤ n) :
    let j := n/2 - (Nat.sqrt (n-1)+1)
    2 ≤ j ∧ U n (n-2*j) = 2^(n-1) - 2*loss n j ∧ U n (n-2*j) ≤ 2^(n-1)-2 := by
  dsimp only
  have h := sqrt_cut hn
  have := loss_pos (n := n) (by omega) h
  have he := centered (k := n/2 - (Nat.sqrt (n-1)+1)) (n := n)
    (a := n-2*(n/2 - (Nat.sqrt (n-1)+1))) (by omega) (by omega)
  omega

/- The central binomial estimates adapt the archived FlatteningCaps proof. -/
def central (n : ℕ) := n.choose (n/2)

theorem central_step (n : ℕ) : central (n+1) ≤ 2 * central n := by
  unfold central
  cases (n+1)/2 with
  | zero =>
    rw [Nat.choose_zero_right]
    have := Nat.choose_pos (show n / 2 ≤ n by omega)
    omega
  | succ k =>
    rw [Nat.choose_succ_succ]
    exact (Nat.add_le_add (Nat.choose_le_middle k n) (Nat.choose_le_middle (k+1) n)).trans
      (by rw [two_mul])

theorem central_decay (m : ℕ) : (m+1)*m.centralBinom^2 ≤ (4^m)^2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (m+1)^2 by positivity)
    have h : (m+2) * (2*(2*m+1))^2 ≤ 16*(m+1)^3 := by nlinarith
    calc
      _ = (m+2) * (2*(2*m+1))^2 * m.centralBinom^2 := by
        rw [mul_assoc,← mul_pow,mul_comm _ (m+1), Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ 16*(m+1)^3 * m.centralBinom^2 := Nat.mul_le_mul_right _ h
      _ = 16*(m+1)^2 * ((m+1)*m.centralBinom^2) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ ih).trans_eq (by rw [pow_succ 4]; ring)

theorem central_decay' (n : ℕ) : (n+1)*central n^2 ≤ 2*(2^n)^2 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2*m ∨ n = 2*m+1 := ⟨n/2,by omega⟩
  · rw [pow_mul]
    unfold central
    rw [show 2*m/2=m by omega]
    change (2*m+1)*m.centralBinom^2 ≤ 2*(4^m)^2
    nlinarith [central_decay m]
  have h := central_step (2*m)
  rw [show central (2*m) = m.centralBinom by unfold central; rw [show 2*m/2=m by omega]; rfl] at h
  rw [pow_succ 2,pow_mul]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans ?_
  change _ ≤ 2*(4^m*2)^2
  linarith [central_decay m]


theorem decay (a : ℕ → ℕ)
    (h : Tendsto (fun n => (a n : ℝ) / Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n => (U n (a n) : ℝ) / 2^(n-1)) atTop (𝓝 0) := by
  have hm : Tendsto (fun n : ℕ => (2:ℝ)*(((a n:ℝ)+2) / Real.sqrt n)) atTop (𝓝 0) := by
    have hu := (h.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))).const_mul 2
    simpa only [Function.comp_apply,← add_div,add_zero,mul_zero] using hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hc := central_decay' (n-1)
  rw [Nat.sub_add_cancel hn] at hc
  have he : (n:ℝ) * (central (n-1):ℝ)^2 ≤ 2 * ((2:ℝ)^(n-1))^2 := by exact_mod_cast hc
  have hs : (central (n-1):ℝ) * Real.sqrt n ≤ 2 * (2:ℝ)^(n-1) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg ((2:ℝ)^(n-1))]
  have hpk : (U n (a n) : ℝ) ≤ ((a n : ℝ)+2) * central (n-1) := by
    exact_mod_cast peak n (a n)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hpk (Real.sqrt_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ a n + (2:ℝ) by positivity)]
variable {K : Type} [Field K] [CharZero K]
    {S T : Type} [Fintype S] [Fintype T] {E : S → Type} {F : T → Type}
    [∀ u, Fintype (E u)] [∀ v, Fintype (F v)]
    {k : S → ℕ} {l : T → ℕ}
    {e : ∀ u, Grad.Forms (Cell n) K (k u) ≃ₗ[K] (E u → K)}
    {f : ∀ v, Grad.Forms (Cell n) K (l v) ≃ₗ[K] (F v → K)}
    {N : Grad.Forms (Cell n) K n →ₗ[K] Matrix (Σ v, F v) (Σ u, E u) K}
    {H : T → S → MvPolynomial (Cell n) K}

theorem rank_below (h : Symbol k l e f N H a) (ha : a + 3 ≤ n) (hne : N ≠ 0) :
    quotient N ≤ U n a ∧ U n a ≤ 2^(n-1)-1 ∧ quotient N < (2:ℝ)^(n-1) := by
  have hr := rank_quotient k l e f N H h (by omega) (by omega) hne
  have ht : U n a < 2^(n-1) := by
    have := strict ha
    have : 0 < 2^(n-1) := by positivity
    omega
  exact ⟨hr,strict ha,lt_of_le_of_lt hr (by exact_mod_cast ht)⟩

end
end PermPaper4Barriers.Band
