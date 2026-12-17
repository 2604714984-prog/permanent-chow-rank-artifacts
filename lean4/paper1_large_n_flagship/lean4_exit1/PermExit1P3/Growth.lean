module

public import PermExit1P3.Bands

@[expose] public section
noncomputable section
namespace PermExit1P3

universe u
open Real
variable {n : ℕ} {U : P3UpstreamInterface}

def Window (n s : ℕ) : Prop := s+2 ≤ n ∧ |(s:ℝ)-n/2| ≤ 4*(n:ℝ)^(3/4:ℝ)+10
def spanFactor (U : P3UpstreamInterface) := 1 + 3/(U.finish.L:ℝ)

structure SelectedTree (U : P3UpstreamInterface) (n : ℕ) where
  y : ℝ
  z : ℝ
  read : ℝ
  skipped : ℝ
  cap : y ≤ 1
  density : exp (-(U.fixed.caps 3).root) ≤ y
  extremal : z-y ≤ y/(n:ℝ)^2
  selection : spanFactor U * skipped - read ≤
    U.finish.base.read * (spanFactor U * (1-U.finish.lam)/U.finish.lam-1) +
      U.returns.selection n
  returned : (2/(n:ℝ))*(U.finish.base.c₀+read-spanFactor U*skipped-
    U.finish.quad.E*√U.finish.z-U.returns.residual n) ≤ z-y

theorem noSelected (h : LocalNumeric (chosenPlan U) n) (w : SelectedTree U n) : False := by
  have hn := localSize h
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have m := (abs_lt.mp h.margin).2
  rw [NumericPlan.remainder, ite_eq_left h.large] at m
  have k := U.finish.margin
  unfold loss at k
  have a := w.selection
  unfold spanFactor at a
  have b : U.finish.base.c₀/2 < U.finish.base.c₀+w.read-spanFactor U*w.skipped-
      U.finish.quad.E*√U.finish.z-U.returns.residual n := by
    unfold spanFactor
    linarith
  have c := (mul_lt_mul_of_pos_left b (div_pos (by norm_num : (0:ℝ)<2) hp)).trans_le
    (w.returned.trans w.extremal)
  field_simp at c
  linarith [w.cap, (div_lt_iff₀ U.finish.base.gap.1).mp h.room]

def bonus (n : ℕ) (y z : ℝ) := (1+1/(n:ℝ)^2)*y-z

structure Selection (U : P3UpstreamInterface) (n : ℕ) where
  cutoff : ℕ
  interval : ⌈(n:ℝ)^(4/5:ℝ)⌉₊ ≤ cutoff ∧ cutoff < ⌊(n:ℝ)^(17/20:ℝ)⌋₊
  read : ℝ
  skipped : ℝ
  jointScore : ℝ
  selected : spanFactor U * skipped - read ≤ jointScore
  good : jointScore ≤ U.finish.base.read *
    (spanFactor U * (1-U.finish.lam)/U.finish.lam-1)+U.returns.selection n

/-- 固定同一个父、两个入口及其合计费用。输入族由槽层子空间实例化。 -/
structure LocalInput (U : P3UpstreamInterface) (n : ℕ) where
  Input : ℕ → Type u
  B : ℝ
  nonneg : 0 ≤ B
  test : Prop
  smallAll : Prop
  coarseTest : test → smallAll
  y : ∀ {s}, Input s → ℝ
  z : ∀ {s}, Input s → ℝ
  unit : ∀ {s} (Y : Input s), 0 ≤ y Y ∧ y Y ≤ 1
  restrictHalf : ∀ {s} (Y : Input s), Window n s → 3/4 < y Y →
    ∃ W : Input s, 1/3 ≤ y W ∧ y W ≤ 3/4 ∧ z W ≤ z Y
  pairing : ∀ {s} (Y : Input s), Window n s →
    ∃ W : Input (n-s-2), y W = 1-z Y ∧ z W ≤ 1-y Y
  bigHead29 : ∀ (h : LocalNumeric (chosenPlan U) n) {s} (Y : Input s),
    Window n s → ¬test → threshold n ≤ B →
    y Y - (activeCoarse U n h).C_big*log n/n ≤ z Y
  below : ∀ {s}, Input s → Input s → Prop
  refl : ∀ {s} (Y : Input s), below Y Y
  trans : ∀ {s} {X Y Z : Input s}, below X Y → below Y Z → below X Z
  size : ∀ {s} {X Y : Input s}, below X Y → y X ≤ y Y
  maximize : ∀ {s} (Y : Input s), Window n s → y Y ≤ 3/4 →
    ∃ X : Input s, below X Y ∧ ∀ W : Input s, below W Y → bonus n (y W) (z W) ≤ bonus n (y X) (z X)
  positiveDensity : LocalNumeric (chosenPlan U) n → ∀ {s} (X : Input s),
    Window n s → ¬test → B < threshold n →
    y X ≤ 3/4 → (∀ W : Input s, below W X → bonus n (y W) (z W) ≤ bonus n (y X) (z X)) →
    B/(n:ℝ)^2 < bonus n (y X) (z X) → exp (-(U.fixed.caps 3).root) ≤ y X
  goodTable : ∀ {s}, Input s → Selection U n → Prop
  commonCutoff : LocalNumeric (chosenPlan U) n → ∀ {s} (X : Input s),
    Window n s → ¬test → B < threshold n →
    y X ≤ 3/4 → (∀ W : Input s, below W X → bonus n (y W) (z W) ≤ bonus n (y X) (z X)) →
    B/(n:ℝ)^2 < bonus n (y X) (z X) → exp (-(U.fixed.caps 3).root) ≤ y X →
    ∃ q : Selection U n, goodTable X q
  returnQuad : LocalNumeric (chosenPlan U) n → ∀ {s} (X : Input s) (q : Selection U n),
    Window n s → ¬test → B < threshold n → goodTable X q →
    (2/(n:ℝ))*(U.finish.base.c₀+q.read-spanFactor U*q.skipped-
      U.finish.quad.E*√U.finish.z-U.returns.residual n) ≤ z X-y X

variable (A : LocalInput U n) (h : LocalNumeric (chosenPlan U) n) {s : ℕ}
include h

theorem smallBelow (Y : A.Input s) (hw : Window n s) (fail : ¬A.test)
    (sm : A.B < threshold n) (cap : A.y Y ≤ 3/4) :
    (1+1/(n:ℝ)^2)*A.y Y-A.B/(n:ℝ)^2 ≤ A.z Y := by
  by_contra! f
  obtain ⟨X,sub,m⟩ := A.maximize Y hw cap
  have sx : A.B/(n:ℝ)^2 < bonus n (A.y X) (A.z X) :=
    lt_of_lt_of_le (by unfold bonus; linarith) (m Y (A.refl Y))
  have capX := (A.size sub).trans cap
  have best := fun W l => m W (A.trans l sub)
  have pos := A.positiveDensity h X hw fail sm capX best sx
  obtain ⟨q,hq⟩ := A.commonCutoff h X hw fail sm capX best sx pos
  have lower := A.returnQuad h X q hw fail sm hq
  have upper : A.z X-A.y X ≤ A.y X/(n:ℝ)^2 := by
    unfold bonus at sx
    have k := div_nonneg A.nonneg (sq_nonneg (n:ℝ))
    rw [one_div] at sx
    simp only [div_eq_mul_inv] at sx k ⊢
    linarith
  exact noSelected h ⟨A.y X,A.z X,q.read,q.skipped,(A.unit X).2,pos,upper,
    q.selected.trans q.good,lower⟩

theorem localGrowth42 (Y : A.Input s) (hs : s+2 ≤ n)
    (actual : |(s:ℝ)-n/2| ≤ 4*(n:ℝ)^(3/4:ℝ)+2) (sm : A.B < threshold n) :
    (A.test → A.smallAll) ∧ (¬A.test →
      A.y Y + mu (A.y Y)/(2*(n:ℝ)^2)-A.B/(n:ℝ)^2 ≤ A.z Y) := by
  refine ⟨A.coarseTest,fun fail => ?_⟩
  have hw : Window n s := ⟨hs,by linarith⟩
  have hn : (3:ℝ) ≤ n := by exact_mod_cast localSize h
  have hp : (0:ℝ) < n := by linarith
  have h2 : (9:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have u := A.unit Y
  by_cases hy : A.y Y ≤ 3/4
  · have a := smallBelow A h Y hw fail sm hy
    have b : mu (A.y Y) ≤ A.y Y := min_le_left .. 
    field_simp at a ⊢
    linarith [u.1]
  obtain ⟨W,lo,hi,sub⟩ := A.restrictHalf Y hw (lt_of_not_ge hy)
  have b := smallBelow A h W hw fail sm hi
  have sb : A.B < 1 := sm.trans_le (Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith : (1:ℝ) ≤ n) (by norm_num))
  have q : 1/4 < A.z Y := by
    field_simp at b
    by_contra! nh
    nlinarith [mul_le_mul_of_nonneg_right (show 1/12 ≤ A.y W - A.z W by linarith)
      (sq_nonneg (n:ℝ))]
  obtain ⟨D,dual,inc⟩ := A.pairing Y hw
  have ref : Window n (n-s-2) := ⟨by omega, by linarith [h.reflection s hs actual]⟩
  have d := smallBelow A h D ref fail sm (by linarith)
  rw [dual] at d
  have low := d.trans inc
  have k : mu (A.y Y) ≤ 1-A.y Y := min_le_right ..
  field_simp at low ⊢
  have non := A.nonneg
  have z : 0 ≤ 1-A.y Y := by linarith [u.2]
  by_contra! ng
  nlinarith [mul_lt_mul_of_pos_right ng (show 0 < (n:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right low (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right k (sq_nonneg (n:ℝ)),
    mul_nonneg z (show 0 ≤ (n:ℝ)^2-1 by linarith),
    mul_nonneg non (sq_nonneg (n:ℝ))]

theorem growth43 (Y : A.Input s) (hs : s+2 ≤ n)
    (actual : |(s:ℝ)-n/2| ≤ 4*(n:ℝ)^(3/4:ℝ)+2) :
    A.smallAll ∨ (threshold n ≤ A.B ∧
      A.y Y - (activeCoarse U n h).C_big*log n/n ≤ A.z Y) ∨
      (A.B < threshold n ∧
      A.y Y + mu (A.y Y)/(2*(n:ℝ)^2)-A.B/(n:ℝ)^2 ≤ A.z Y) := by
  by_cases t : A.test
  · exact Or.inl (A.coarseTest t)
  rcases le_or_gt (threshold n) A.B with big|sm
  · exact Or.inr (Or.inl ⟨big,A.bigHead29 h Y ⟨hs,by linarith⟩ t big⟩)
  exact Or.inr (Or.inr ⟨sm,(localGrowth42 A h Y hs actual sm).2 t⟩)

end PermExit1P3
