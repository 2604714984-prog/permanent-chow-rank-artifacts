module

public import PermExit1P3.Window

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real Finset

def pointMass (m : ℕ) (x : ℝ) (i : ℕ) := x^i*(1-x)^(m-i)*m.choose i

theorem successiveMass {m i : ℕ} (x : ℝ) (hi : i < m) :
    pointMass m x (i+1)*((i:ℝ)+1)*(1-x) = pointMass m x i*((m:ℝ)-i)*x := by
  have e : (m.choose (i+1):ℝ)*(i+1) = m.choose i*((m:ℝ)-i) := by
    rw [← Nat.cast_sub hi.le]
    exact_mod_cast Nat.choose_succ_right_eq m i
  unfold pointMass
  have h : (1-x)^(m-i) = (1-x)^(m-(i+1))*(1-x) := by
    rw [← pow_succ,show m-(i+1)+1=m-i by omega]
  rw [h,pow_succ]
  linarith only [congrArg (fun v => x^i*(1-x)^(m-(i+1))*x*(1-x)*v) e]

theorem massMode {m a : ℕ} {x : ℝ} (hx : 0 < x) (hy : x < 1)
    (eq : (m:ℝ)*x=a) (ha : a ≤ m) (i : ℕ) (hi : i ≤ m) :
    pointMass m x i ≤ pointMass m x a := by
  have pos (j : ℕ) : 0 ≤ pointMass m x j := by
    have := sub_pos.mpr hy
    unfold pointMass; positivity
  have diff (j : ℕ) (hj : j < m) :
      (pointMass m x (j+1)-pointMass m x j)*(((j:ℝ)+1)*(1-x)) =
        pointMass m x j*((a:ℝ)-j-1+x) := by
    rw [← eq]
    linarith only [successiveMass x hj]
  have hp (j : ℕ) : 0 < ((j:ℝ)+1)*(1-x) := mul_pos (by positivity) (by linarith)
  rcases le_total i a with h|h
  · suffices H : ∀ k, i+k ≤ a → pointMass m x i ≤ pointMass m x (i+k) by
      simpa [Nat.add_sub_of_le h] using H (a-i) (by omega)
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      apply (ih (by omega)).trans
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_left _ (hp (i+k))
      rw [← Nat.add_assoc,diff (i+k) (by omega)]
      have l : ((i+k:ℕ):ℝ)+1 ≤ a := by exact_mod_cast (show i+k+1 ≤ a by omega)
      exact mul_nonneg (pos _) (by linarith)
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      apply le_trans _ (ih (by omega))
      apply sub_nonpos.mp
      apply nonpos_of_mul_nonpos_left _ (hp j)
      rw [diff _ hi]
      have l : (a:ℝ) ≤ j := by exact_mod_cast hj
      exact mul_nonpos_of_nonneg_of_nonpos (pos _) (by linarith)

theorem massBounds {m a : ℕ} {x : ℝ} (hx : 0 < x) (hy : x < 1)
    (eq : (m:ℝ)*x=a) (ha : a ≤ m) :
    1 ≤ ((m:ℝ)+1)*pointMass m x a ∧ pointMass m x a ≤ 1 := by
  have hs : ∑ i ∈ range (m+1), pointMass m x i = 1 := by
    unfold pointMass
    rw [← add_pow,show x+(1-x)=1 by ring,one_pow]
  have h := sum_le_sum (s:=range (m+1)) (fun i hi =>
    massMode hx hy eq ha i (mem_range_succ_iff.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,hs] at h
  have hp := sub_pos.mpr hy
  exact ⟨h,(single_le_sum (f:=pointMass m x) (fun i _ => by unfold pointMass; positivity)
    (mem_range_succ_iff.mpr ha)).trans_eq hs⟩

theorem entropyMean {m a : ℕ} {x : ℝ} (hx : 0 < x) (hy : x < 1)
    (eq : (m:ℝ)*x=a) (ha : a ≤ m) :
    (2:ℝ)^((m:ℝ)*binaryEntropy x) * (x^a*(1-x)^(m-a)) = 1 := by
  have hp := sub_pos.mpr hy
  have l : log 2 ≠ 0 := ne_of_gt (log_pos (by norm_num))
  rw [Real.rpow_def_of_pos (by norm_num),
    ← Real.exp_log (show 0 < x^a*(1-x)^(m-a) by positivity),← Real.exp_add,
    log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub ha,← eq]
  conv_rhs => rw [← Real.exp_zero]
  apply congrArg Real.exp
  unfold binaryEntropy
  field_simp
  ring

theorem entropyRounding (m a : ℕ) (ha : 0 < a) (hm : a < m) :
    let t := (2:ℝ)^((m:ℝ)*binaryEntropy ((a:ℝ)/m))
    t/((m:ℝ)+1) ≤ layer m a ∧ layer m a ≤ t := by
  have hp : (0:ℝ) < m := by exact_mod_cast ha.trans hm
  have hx : (0:ℝ) < (a:ℝ)/m := by positivity
  have hy : (a:ℝ)/m < 1 := (div_lt_one hp).mpr (by exact_mod_cast hm)
  have eq := mul_div_cancel₀ (a:ℝ) hp.ne'
  have b := massBounds hx hy eq hm.le
  have h := entropyMean hx hy eq hm.le
  let t := (2:ℝ)^((m:ℝ)*binaryEntropy ((a:ℝ)/m))
  have ht : 0 < t := by unfold t; positivity
  have e : t*pointMass m ((a:ℝ)/m) a=layer m a := by
    unfold pointMass layer t
    rw [← mul_assoc,h,one_mul]
  dsimp only
  rw [div_le_iff₀ (by positivity),← e]
  change t ≤ _ ∧ _ ≤ t
  constructor
  · linarith only [mul_le_mul_of_nonneg_left b.1 ht.le]
  · linarith only [mul_le_mul_of_nonneg_left b.2 ht.le]

end PermExit1P3
