module

public import PermExit1P2.Thinning

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

variable {α : Type} [DecidableEq α]

theorem bernVariance (S : Finset α) (p a : ℝ) :
    bernOver S p (fun T => ((T.card:ℝ)-a)^2) = p*(1-p)*S.card+(p*S.card-a)^2 := by
  induction S using Finset.induction_on generalizing a with
  | empty => simp [bernOver]
  | @insert i S hi ih =>
    rw [bernInsert hi,card_insert_of_notMem hi]
    have e : bernOver S p (fun T => (((insert i T).card:ℝ)-a)^2) =
        bernOver S p (fun T => ((T.card:ℝ)-(a-1))^2) := by
      apply sum_congr rfl
      intro T ht
      dsimp only
      rw [card_insert_of_notMem (fun h => hi (mem_powerset.mp ht h))]
      push_cast
      ring
    rw [e,ih,ih]
    push_cast
    ring

theorem bernHalf (S : Finset α) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (k : ℕ) (hk : 2*(k:ℝ) ≤ p*S.card) :
    1/2 ≤ binEvent S.card p (k ≤ ·) := by
  let μ := p*S.card
  let bad := fun T : Finset α => if k ≤ T.card then (0:ℝ) else 1
  have pm : 0 ≤ μ := by unfold μ;positivity
  have g : bernOver S p (fun T => bad T + if k ≤ T.card then 1 else 0) = 1 := by
    have e : (fun T => bad T + if k ≤ T.card then 1 else 0) = fun _ => 1 := by
      funext T
      unfold bad
      split <;> simp
    rw [e,bernConst]
  rw [bernAdd,bernTail] at g
  have d : bernOver S p (fun T => bad T*(μ/2+1)^2) ≤
      bernOver S p (fun T => ((T.card:ℝ)-μ)^2) := by
    apply bernMono S hp hq
    intro T _
    dsimp only [bad]
    split
    · rw [zero_mul];exact sq_nonneg _
    · next h =>
      have a : (T.card:ℝ)+1 ≤ k := by exact_mod_cast (show T.card+1 ≤ k by omega)
      have e : μ/2+1 ≤ μ-T.card := by unfold μ;linarith
      rw [one_mul,← neg_sq ((T.card:ℝ)-μ),neg_sub]
      exact pow_le_pow_left₀ (by positivity) e _
  rw [bernVariance] at d
  have e : bernOver S p (fun T => bad T*(μ/2+1)^2) = bernOver S p bad*(μ/2+1)^2 := by
    rw [bernOver,bernOver,sum_mul]
    simp only [mul_assoc]
  rw [e, show p*(1-p)*S.card=μ*(1-p) by unfold μ;ring,
    show p*S.card-μ=0 by exact sub_self _] at d
  have ha : μ*(1-p) ≤ μ := mul_le_of_le_one_right pm (by linarith)
  have hb : 2*μ ≤ (μ/2+1)^2 := by nlinarith [sq_nonneg (μ-2)]
  by_contra! h
  have hc := mul_lt_mul_of_pos_right (show 1/2 < bernOver S p bad by linarith)
    (by positivity : 0 < (μ/2+1)^2)
  linarith

universe u
variable {K : Type u} [Field K] {n : ℕ}

def dependentEvent (L : Parent K n) (T : Finset (Fin n)) : ℝ :=
  if 0 < nullity L T then 1 else 0

theorem thinningRate : ((1:ℝ)/256)^2000 = 2*sam := by
  have e : (1:ℝ)/256 = 2^(-8:ℤ) := by norm_num
  rw [e, ← zpow_natCast ((2:ℝ)^(-8:ℤ)) 2000,← zpow_mul, sam, mul_comm (2:ℝ), ← zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem doubleSam : 2*sam ∈ Set.Icc (0:ℝ) 1 := by
  rw [← thinningRate]
  exact ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem smallBernMean {x B : ℝ} (a : SampleScale n x) (L : Parent K n)
    (hB : B ∈ Set.Icc 0 (power n (-1) 8))
    (encounter : bernOver univ (1/256) (dependentEvent L) ≤ 18*B) :
    2*forcedMean L ∅ (2*sam) ≤ B*(n:ℝ)^(-100:ℤ) := by
  let p := (1:ℝ)/256
  let F := dependentEvent L
  have hp : p ∈ Set.Icc (0:ℝ) 1 := by unfold p;constructor <;> norm_num
  have mono : ∀ i T, F T ≤ F (insert i T) := by
    intro i T
    unfold F dependentEvent
    split
    · next h => rw [ite_eq_left (h.trans_le (nullityInsert _ _ _))]
    · split <;> norm_num
  have ind : ∀ T, F T = 0 ∨ F T = 1 := by
    intro T
    unfold F dependentEvent
    split <;> simp
  have nn : ∀ T, 0 ≤ F T := fun T => by rcases ind T with d|d <;> simp [d]
  have small := (thinningPower univ F hp ind mono 2000).trans
    (pow_le_pow_left₀ (bernPositive univ hp.1 hp.2 nn) encounter 2000)
  have ha : 0 ≤ p^2000 := pow_nonneg hp.1 _
  have hb := pow_le_one₀ hp.1 hp.2 (n:=2000)
  unfold p at ha hb small
  rw [thinningRate] at ha hb small
  have h : forcedMean L ∅ (2*sam) ≤ n*bernOver univ (2*sam) F := by
    have g : forcedMean L ∅ (2*sam) = bernOver univ (2*sam) (nullity L) := by
      simp [forcedMean,bernWeight,bernOver]
    have e : n*bernOver univ (2*sam) F = bernOver univ (2*sam) (fun T => n*F T) := by
      rw [bernOver,bernOver,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [g,e]
    apply bernMono _ ha hb
    intro T _
    unfold F dependentEvent
    split
    · rw [mul_one]
      have hh : T.card ≤ n := by simpa using card_le_univ T
      exact (sub_le_self _ (by unfold dim;positivity : 0 ≤ dim (slotSpan L T))).trans
        (by exact_mod_cast hh)
    · next h => rw [mul_zero];exact le_of_not_gt h
  apply le_trans _ (a.sample.2 B hB)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left small (by positivity))) (by norm_num)

theorem smallFixedLoss {x B : ℝ} (a : SampleScale n x) (L : Parent K n)
    (hB : B ∈ Set.Icc 0 (power n (-1) 8))
    (encounter : bernOver univ (1/256) (dependentEvent L) ≤ 18*B) :
    totalMean L ∅ ⌊sam*n⌋₊ ≤ B*(n:ℝ)^(-100:ℤ) := by
  obtain ⟨ha,hb⟩ := doubleSam
  have hn : 0 ≤ sam*n := by unfold sam;positivity
  have d := bernHalf (univ : Finset (Fin n)) ha hb ⌊sam*n⌋₊ (by
      rw [card_univ,Fintype.card_fin]; linarith [Nat.floor_le hn])
  rw [card_univ,Fintype.card_fin] at d
  have g := fixedLoss L ha hb a.sample.1
  have u : 0 ≤ totalMean L ∅ ⌊sam*n⌋₊ :=
    div_nonneg (sum_nonneg fun _ _ => nullityNonneg _ _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right d u,g,smallBernMean a L hB encounter]
