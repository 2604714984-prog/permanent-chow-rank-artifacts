module

public import PermExit1P3.Plan

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real
def radius (n : ℕ) := ⌈4 * (n:ℝ)^(3/4:ℝ)⌉₊
def align (j l : ℕ) := j + (l-j)%2
def headAt (n l : ℕ) := align (n / 2 - radius n) l
def arrows (n l : ℕ) := (l - headAt n l)/2
def threshold (n : ℕ) := (n:ℝ)^(-1/8:ℝ)
def mu (x : ℝ) := min x (1-x)

structure Bands (n : ℕ) where
  left : ℕ
  right : ℕ
  ends : left + right = n
  room : headAt n left + 4 ≤ left ∧ headAt n right + 4 ≤ right

variable {n : ℕ} {U : P3UpstreamInterface}
def Bands.count (b : Bands n) := arrows n b.left + arrows n b.right

theorem arrowCount (b : Bands n) (hn : 2 ≤ n) :
    b.count ≤ radius n ∧ b.count ≤ n ∧ (b.count : ℝ) ≤ 5 * (n:ℝ)^(3/4:ℝ) := by
  have h := b.ends
  have r := b.room
  have h1 : b.count ≤ radius n ∧ b.count ≤ n := by
    unfold Bands.count arrows
    unfold headAt align at *
    omega
  have a : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have c := Real.one_le_rpow a (by norm_num : (0:ℝ) ≤ 3/4)
  have k := Nat.ceil_lt_add_one (show 0 ≤ 4 * (n:ℝ)^(3/4:ℝ) by positivity)
  refine ⟨h1.1,h1.2,?_⟩
  have t : (b.count : ℝ) ≤ radius n := by exact_mod_cast h1.1
  unfold radius at t
  linarith

theorem sampleLog (h : LocalNumeric (chosenPlan U) n) : 8000 < log n := by
  have s := (U.schedule.tree n ((chosenPlan U).base.trans h.large)).sample
  have h1 : (1:ℝ) ≤ sampleRate * n := (Nat.one_le_floor_iff _).mp s
  unfold sampleRate at h1
  rw [one_div, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h1
  have h2 : (2:ℝ)^16001 ≤ n := by simpa using h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  norm_num at h3
  linarith [Real.log_two_gt_d9]

theorem logPower (x : ℝ) (hx : 0 < x) (h : 8000 < log x) :
    5 * log x ≤ x^(3/40:ℝ) := by
  let t := log x * (3/80)
  have ht : 0 ≤ t := by unfold t; linarith
  have e : x^(3/40:ℝ) = (exp t)^2 := by
    rw [Real.rpow_def_of_pos hx, sq, ← exp_add]
    unfold t; congr 1; ring
  rw [e]
  have le := pow_le_pow_left₀ (by linarith : 0 ≤ t+1) (Real.add_one_le_exp t) 2
  apply le_trans _ le
  unfold t
  nlinarith

theorem localSize (h : LocalNumeric (chosenPlan U) n) : 3 ≤ n :=
  U.schedule.large.1.trans ((chosenPlan U).base.trans h.large)

theorem coarseAbsorb (h : LocalNumeric (chosenPlan U) n) (b : Bands n)
    (B : ℝ) (big : threshold n ≤ B) :
    (b.count : ℝ) * (activeCoarse U n h).C_big * log n / n ≤ B/2 := by
  have hn := localSize h
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have a := (arrowCount b (by omega)).2.2
  have l := sampleLog h
  have lp := logPower n hp l
  have c : (activeCoarse U n h).C_big ≤ (n:ℝ)^(1/20:ℝ)/2 := by
    have ht := (activeCoarse U n h).absorb
    have i : (activeCoarse U n h).C_big * (n:ℝ)^(-1/20:ℝ) ≤ 1/2 :=
      le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
        (activeCoarse U n h).pos.le) ht
    rw [neg_div, Real.rpow_neg hp.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at i
    linarith
  have ll : 0 ≤ log n := by linarith
  have cp := (activeCoarse U n h).pos
  calc
    _ ≤ (5 * (n:ℝ)^(3/4:ℝ)) * ((n:ℝ)^(1/20:ℝ)/2) * ((n:ℝ)^(3/40:ℝ)/5) / n := by
      have hl : log n ≤ (n:ℝ)^(3/40:ℝ)/5 := by linarith
      gcongr
    _ = threshold n / 2 := by
      rw [show threshold n = (n:ℝ)^(-1/8:ℝ) by rfl, div_eq_iff hp.ne']
      have e : (n:ℝ)^(3/4:ℝ)*(n:ℝ)^(1/20:ℝ)*(n:ℝ)^(3/40:ℝ) =
          (n:ℝ)^(-1/8:ℝ)*n := by
        rw [← Real.rpow_add hp, ← Real.rpow_add hp,
          show (3/4:ℝ)+1/20+3/40 = -1/8+1 by norm_num, Real.rpow_add hp,Real.rpow_one]
      linarith
    _ ≤ _ := by linarith

theorem smallAbsorb (b : Bands n) (hn : 2 ≤ n) (B : ℝ) (hb : 0 ≤ B) :
    (b.count:ℝ) * ((B/(n:ℝ)^2+B/(n:ℝ)^2)/2) = b.count * B/(n:ℝ)^2 ∧
    b.count * B/(n:ℝ)^2 ≤ B/2 := by
  have a : (b.count:ℝ) ≤ n := by exact_mod_cast (arrowCount b hn).2.1
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · ring
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right (show 2*(b.count:ℝ) ≤ (n:ℝ)^2 by nlinarith) hb]

theorem gammaCap (hn : 2 ≤ n) {B M A P : ℝ}
    (hb : B ≤ 2) (hm : M ≤ 1/2) (ha : A ≤ 2)
    (h : 1/2 ≤ P ∨ threshold n/2 ≤ P) :
    B+M+A ≤ 5 ∧ 5 ≤ (36*(n:ℝ)^2+11)*P := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ n := by linarith
  have l : (n:ℝ)⁻¹ ≤ threshold n := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have m : (n:ℝ)⁻¹ ≤ 2*P := by rcases h with h|h <;> linarith [inv_le_one_of_one_le₀ h1]
  have p := (inv_le_iff_one_le_mul₀ (by positivity : (0:ℝ)<n)).mp m
  have pp : 0 ≤ P := by linarith [show 0 ≤ (n:ℝ)⁻¹ by positivity]
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left p (show (0:ℝ) ≤ n by positivity)]⟩

end PermExit1P3
