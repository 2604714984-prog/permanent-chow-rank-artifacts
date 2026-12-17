module

public import PermExit1P3.Tail
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real

def uniformLittleO {I : ℕ → Type*} (legal : ∀ n, I n → Prop)
    (f g : ∀ n, I n → ℝ) : Prop :=
  (∀ n i, legal n i → 0 ≤ g n i) ∧
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ i, legal n i → |f n i| ≤ ε * g n i

def scale1 : (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) × (ℕ → ℝ → ℝ) :=
  ((1 / 2^16001, 1/32, 1/8, 19/20, 4/5, 17/20), fun n B => B / (n:ℝ)^100)

def drift (b : ℕ) (d₃ d₅ : ℝ) : ℝ := max (max d₃ d₅) (22*b)

theorem driftBoth (b : ℕ) (d₃ d₅ : ℝ) :
    d₃ ≤ drift b d₃ d₅ ∧ d₅ ≤ drift b d₃ d₅ ∧ 22*b ≤ drift b d₃ d₅ :=
  ⟨le_max_of_le_left (le_max_left ..), le_max_of_le_left (le_max_right ..), le_max_right ..⟩

structure FixedCaps where
  C : ℝ
  K : ℝ
  root : ℝ
  big : ℝ
  d₃ : ℝ
  d₅ : ℝ
  coarse₃ : ℝ
  coarse₅ : ℝ
  bad : ℕ → ℝ

structure CoarseScale (n : ℕ) where
  C_big : ℝ
  pos : 0 < C_big
  absorb : C_big * ((n:ℝ)^(-1/4+1/20:ℝ) * √(log n) + (n:ℝ)^(-1/20:ℝ)) ≤ 1/2
  tail : 2 * exp (-(n:ℝ)^(11/20:ℝ)) ≤ log n / n

structure FixedSpec where
  caps : ℕ → FixedCaps
  fine : ℕ → ℕ → FixedCaps → ℝ → Prop
  coarse : ℕ → FixedCaps → ℝ → Prop
  valid : ∀ b ≥ 3, 0 < (caps b).C ∧ (caps b).C + 2*b + 4 ≤ (caps b).K
  limit : ∀ b ≥ 3, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, (caps b).bad n ≤ ε
  moment : ∀ b ≥ 3, let c := caps b
    ∃ N, ∀ n ≥ N, fine n b c (drift b c.d₃ c.d₅)
  largeHead : let c := caps 3
    ∃ N, ∀ n ≥ N, coarse n c (drift 3 c.coarse₃ c.coarse₅) ∧
      ∃ s : CoarseScale n, s.C_big = c.big

structure FixedDegreePlan (F : FixedSpec) (b : ℕ) where
  N : ℕ
  large : 3 ≤ N
  fine : ∀ n ≥ N, let c := F.caps b
    F.fine n b c (drift b c.d₃ c.d₅)
  coarse : b = 3 → ∀ n ≥ N, CoarseScale n
  uniformCoarse : ∀ h n hn, let c := F.caps 3
    (coarse h n hn).C_big = c.big ∧ F.coarse n c (drift 3 c.coarse₃ c.coarse₅)
  limit : ∀ ε : ℝ, 0 < ε → ∃ M ≥ N, ∀ n ≥ M, (F.caps b).bad n ≤ ε

def scale2 (F : FixedSpec) (b : ℕ) (hb : 3 ≤ b) :
    {p : FixedDegreePlan F b // ∀ n ≥ p.N, (F.caps b).bad n ≤ 1 ∧
      (F.caps b).C + 2*b + 4 ≤ (F.caps b).K} := by
  let a := (F.moment b hb).choose
  let d := F.largeHead.choose
  let e := (F.limit b hb 1 one_pos).choose
  let N := max (max 3 a) (max d e)
  have ha : a ≤ N := le_max_of_le_left (le_max_right ..)
  have hd : d ≤ N := le_max_of_le_right (le_max_left ..)
  have he : e ≤ N := le_max_of_le_right (le_max_right ..)
  have hs := fun n (hn : N ≤ n) => F.largeHead.choose_spec n (hd.trans hn)
  refine ⟨⟨N, le_max_of_le_left (le_max_left ..),
    fun n hn => (F.moment b hb).choose_spec n (ha.trans hn),
    fun _ n hn => (hs n hn).2.choose,
    fun _ n hn => ⟨(hs n hn).2.choose_spec, (hs n hn).1⟩, ?_⟩, ?_⟩
  · intro ε hε
    obtain ⟨M,hM⟩ := F.limit b hb ε hε
    exact ⟨max N M, le_max_left .., fun n hn => hM n ((le_max_right ..).trans hn)⟩
  · exact fun n hn => ⟨(F.limit b hb 1 one_pos).choose_spec n (he.trans hn), (F.valid b hb).2⟩

def density (F : FixedSpec) := min (1/4) (exp (-(F.caps 3).root))

structure FourSpec (F : FixedSpec) where
  gap : ℝ
  positive : 0 < gap
  four : ℕ → ℝ → ℝ → ℝ → Prop
  johnson : ∃ N, ∀ n ≥ N, four n (density F) (F.caps 3).K gap

structure ThreeStepPlan {F : FixedSpec} (J : FourSpec F) where
  three : FixedDegreePlan F 3
  N : ℕ
  large : three.N ≤ N
  four : ∀ n ≥ N, J.four n (density F) (F.caps 3).K J.gap
  c₀ : ℝ
  gap : 0 < c₀ ∧ c₀ ≤ J.gap
  read : ℝ
  cost : read = 2*(F.caps 3).K/3 ∧ 0 < read

def scale3 {F : FixedSpec} (J : FourSpec F) :
    {p : ThreeStepPlan J // p.three = (scale2 F 3 le_rfl).val ∧
      0 < density F ∧ 0 < p.c₀ ∧ p.read = 2*(F.caps 3).K/3} := by
  let t := (scale2 F 3 le_rfl).val
  have h := F.valid 3 le_rfl
  have hk : 0 < 2*(F.caps 3).K/3 := by linarith
  exact ⟨⟨t, max t.N J.johnson.choose, le_max_left ..,
    fun n hn => J.johnson.choose_spec n ((le_max_right ..).trans hn),
    J.gap, ⟨J.positive, le_rfl⟩, _, rfl, hk⟩,
    rfl, lt_min (by norm_num) (exp_pos _), J.positive, rfl⟩

def loss (C E : ℝ) (L : ℕ) (lam z : ℝ) :=
  C*((1+3/(L:ℝ))*(1-lam)/lam-1)+E*√z

variable {F : FixedSpec} {J : FourSpec F}

theorem scale4 (p : ThreeStepPlan J) (E : ℝ) (hE : 0 < E) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ lam : ℝ, 1/3 < lam ∧ lam < 1/2 ∧
      ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ loss p.read E L lam z < p.c₀/3 := by
  have hc := p.gap.1
  have hr := p.cost.2
  obtain ⟨L,hL⟩ := exists_nat_gt (max 3 (54*p.read/p.c₀))
  obtain ⟨h3,h54⟩ := max_lt_iff.mp hL
  have hpos : (0:ℝ) < L := by linarith
  let t := 3/(L:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := (div_lt_one hpos).mpr h3
  have ht2 : 9*p.read/(L:ℝ) < p.c₀/6 := by
    rw [div_lt_iff₀ hpos]
    linarith [(div_lt_iff₀ hc).mp h54]
  let s := min 1 (p.c₀/(12*E))
  have hs : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left .. 
  have hs2 : s * (12*E) ≤ p.c₀ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨L, by exact_mod_cast (show (1:ℝ) ≤ L by linarith), 1/(2+t), ?_, ?_,
    s^2, by positivity, by nlinarith, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  · have e : (1+t)*(1-1/(2+t))/(1/(2+t))-1 = 2*t+t^2 := by field_simp; ring
    unfold loss
    rw [Real.sqrt_sq hs.le, show 3/(L:ℝ) = t by rfl, e]
    have h : p.read * (2*t+t^2) ≤ p.read * (3*t) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hr.le
    rw [show p.read*(3*t) = 9*p.read/(L:ℝ) by unfold t; ring] at h
    linarith

end PermExit1P3
