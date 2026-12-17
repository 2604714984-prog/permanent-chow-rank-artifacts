module

public import PermExit1P3.Window

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real

structure HeightMargins (n : ℕ) : Prop where
  cost : Entropy28 n
  floor : 3*power4 n < heightFloor n
  outside : outsideRate n*(n:ℝ)^4 ≤ power5 n
  neg : -2*power4 n+power5 n < 0
  raw : ∀ s z P x y J e : ℝ, 0 ≤ s → 0 ≤ z → 0 ≤ P → 0 ≤ x → x ≤ s →
    0 ≤ y → y ≤ s → 0 ≤ J → J ≤ (n:ℝ)^4 → 0 ≤ e → e ≤ power4 n →
    -P+(e+outsideRate n*J)*(x+z)-heightFloor n*s-x-y ≤
      -P+(power4 n+power5 n)*(x+z)-3*power4 n*x
  relaxed : ∀ z x : ℝ, 0 ≤ z → 0 ≤ x →
    (power4 n+power5 n)*(x+z)-3*power4 n*x ≤ (-2*power4 n+power5 n)*x+2*power4 n*z

variable {n : ℕ} {U : P3UpstreamInterface}

theorem heightPowers (h : 3 ≤ n) :
    0 < power4 n ∧ power4 n ≤ 1/81 ∧ power5 n ≤ power4 n ∧
    outsideRate n*(n:ℝ)^4 ≤ power5 n := by
  have hp : (3:ℝ) ≤ n := by exact_mod_cast h
  have h10 : (8:ℝ) ≤ (n:ℝ)^10 := by
    calc
      _ ≤ (3:ℝ)^10 := by norm_num
      _ ≤ _ := by gcongr
  unfold power4 power5 outsideRate
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · have a : 1/(n:ℝ)^4 ≤ 1/(3:ℝ)^4 := by gcongr
    linarith
  · field_simp; linarith
  · field_simp; exact h10

theorem margins (c : Entropy28 n) : HeightMargins n := by
  have h := c.boards.window.n3
  obtain ⟨hp,h4,h5,ho⟩ := heightPowers h
  have hd : 3*power4 n < heightFloor n := by linarith [heightHalf h]
  refine ⟨c,hd,ho,by linarith,?_,?_⟩
  · intro s z P x y J e _ hz _ hx hs hy _ _ hj _ he
    have a := (mul_le_mul_of_nonneg_left hj (show 0 ≤ outsideRate n by unfold outsideRate; positivity)).trans ho
    have b := mul_le_mul_of_nonneg_right (add_le_add he a) (add_nonneg hx hz)
    have d := mul_le_mul hd.le hs hx (by linarith)
    linarith
  · intro z x hz _
    linarith [mul_le_mul_of_nonneg_right h5 hz]

def NumericM (U : P3UpstreamInterface) (n : ℕ) : Prop :=
  3 ≤ n ∧ LocalNumeric (chosenPlan U) n ∧ HeightMargins n ∧ WWindowBounds n ∧
    WBoardScale n ∧ Entropy28 n ∧ TailCoeff n (center n) < 1/2 ∧ 5 ≤ primary n

theorem numericOfEntropy (h : LocalNumeric (chosenPlan U) n) (c : Entropy28 n) :
    NumericM U n :=
  ⟨localSize h,h,margins c,c.boards.window,c.boards,c,c.tail,(c.boards.window.last true).2.1⟩

theorem eventuallyM_of_entropy (U : P3UpstreamInterface)
    (bounds : ∃ M, ∀ n ≥ M, Entropy28 n) : ∃ N ≥ 3, ∀ n ≥ N, NumericM U n := by
  obtain ⟨a,ha,localNum⟩ := (scale6 U).property
  obtain ⟨b,hb⟩ := bounds
  exact ⟨max a b,ha.trans (le_max_left ..),fun n hn =>
    numericOfEntropy (localNum n ((le_max_left ..).trans hn)) (hb n ((le_max_right ..).trans hn))⟩

end PermExit1P3
