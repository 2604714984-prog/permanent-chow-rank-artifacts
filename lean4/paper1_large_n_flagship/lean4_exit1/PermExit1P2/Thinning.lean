module

public import PermExit1P2.Opening
public import PermExit1P2.Absorption

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem bernConst (S : Finset α) (p c : ℝ) : bernOver S p (fun _ => c) = c := by
  rw [bernOver, ← sum_mul,sum_pow_mul_eq_add_pow,show p+(1-p)=1 by ring,one_pow,one_mul]

omit [DecidableEq α] in
theorem bernAdd (S : Finset α) (p : ℝ) (F G : Finset α → ℝ) :
    bernOver S p (fun T => F T+G T) = bernOver S p F+bernOver S p G := by
  simp only [bernOver,mul_add,sum_add_distrib]

omit [DecidableEq α] in
theorem bernMono (S : Finset α) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {F G : Finset α → ℝ} (h : ∀ T ⊆ S, F T ≤ G T) :
    bernOver S p F ≤ bernOver S p G := by
  have ha := sub_nonneg.mpr hq
  exact sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (h j (mem_powerset.mp hj)) (by positivity)

theorem bernSize (S : Finset α) (p : ℝ) : bernOver S p (fun T => T.card) = p*S.card := by
  induction S using Finset.induction_on with
  | empty => simp [bernOver]
  | @insert i S hi ih =>
    rw [bernInsert hi,card_insert_of_notMem hi]
    have a : bernOver S p (fun T => ((insert i T).card:ℝ)) =
        bernOver S p (fun T => (T.card:ℝ)+1) := by
      apply sum_congr rfl
      intro T ht
      dsimp only
      rw [card_insert_of_notMem (fun h => hi (mem_powerset.mp ht h))]
      push_cast
      rfl
    rw [a,bernAdd,bernConst,ih]
    push_cast
    ring

theorem bernTailLower (S : Finset α) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (k : ℕ) :
    p*S.card ≤ k+S.card*binEvent S.card p (k ≤ ·) := by
  have a : bernOver S p (fun T => (T.card:ℝ)) ≤
      bernOver S p (fun T => (k:ℝ)+S.card*(if k ≤ T.card then 1 else 0)) := by
    apply bernMono S hp hq
    intro T h
    split
    · rw [mul_one]
      exact (show (T.card:ℝ) ≤ S.card by exact_mod_cast card_le_card h).trans
        (le_add_of_nonneg_left (by positivity))
    · next hh =>
      rw [mul_zero,add_zero]
      exact_mod_cast (le_of_not_ge hh)
  rw [bernSize,bernAdd,bernConst] at a
  refine a.trans_eq ?_
  rw [← bernTail S p,bernOver,bernOver,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

/-- 逐位分裂。指数参数 u 可变，保留率 q 不超过 p exp(−u)。 -/
theorem exponentialStep {p q u a b : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u)
    (hq : q ≤ p*exp (-u)) (lo : a ≤ b) (hi : b ≤ a+1) :
    (1-p)*exp (-u*a)+p*exp (-u*b) ≤ exp (-u*((1-q)*a+q*b)) := by
  let d := u*(b-a)
  have hd : 0 ≤ d := mul_nonneg hu (sub_nonneg.mpr lo)
  have h := Real.exp_le_exp.mpr (show -u ≤ -d by
    exact neg_le_neg (mul_le_of_le_one_right hu (by linarith)))
  have h₁ : exp (-d) + d*exp (-d) ≤ 1 := by
    have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp d) (exp_pos (-d)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at a
    linarith
  have h₂ := hq.trans (mul_le_mul_of_nonneg_left h hp)
  have g : (1-p)+p*exp (-d) ≤ exp (-q*d) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_right h₂ hd,
      Real.add_one_le_exp (-q*d)]
  rw [show -u*b = -u*a + -d by unfold d;ring,
    show -u*((1-q)*a+q*b) = -u*a + -q*d by unfold d;ring,exp_add,exp_add]
  linarith only [mul_le_mul_of_nonneg_left g (exp_pos (-u*a)).le]

theorem smallerRate (S : Finset α) (F : Finset α → ℝ) {p q u : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (hu : 0 ≤ u)
    (rate : q ≤ p*exp (-u))
    (step : ∀ i T, F T ≤ F (insert i T) ∧ F (insert i T) ≤ F T+1) :
    bernOver S p (fun T => exp (-u*F T)) ≤ exp (-u * bernOver S q F) := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp [bernOver]
  | @insert i S hi ih =>
    let G := fun T => F (insert i T)
    have a := ih F step
    have d := ih G (fun j T => by unfold G; rw [insert_comm];exact step _ _)
    have x : bernOver S q F ≤ bernOver S q G :=
      bernMono S hq.1 hq.2 fun T _ => (step i T).1
    have y : bernOver S q G ≤ bernOver S q (fun T => F T+1) :=
      bernMono S hq.1 hq.2 fun T _ => (step i T).2
    rw [bernAdd,bernConst] at y
    rw [bernInsert hi,bernInsert hi]
    exact (add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left d hp.1)).trans (exponentialStep hp.1 hu rate x y)

omit [DecidableEq α] in
theorem bernPositive (S : Finset α) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    {F : Finset α → ℝ} (nn : ∀ T, 0 ≤ F T) : 0 ≤ bernOver S p F :=
  (bernConst S p 0).symm.le.trans (bernMono S hp hq fun T _ => nn T)

theorem thinningProduct (S : Finset α) (F : Finset α → ℝ) {p q : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (ind : ∀ T, F T = 0 ∨ F T = 1) (mono : ∀ i T, F T ≤ F (insert i T)) :
    bernOver S (p*q) F ≤ bernOver S p F * bernOver S q F := by
  induction S using Finset.induction_on generalizing F with
  | empty => rcases ind ∅ with a|a <;> simp [bernOver,a]
  | @insert i S hi ih =>
    let G := fun T => F (insert i T)
    have a := ih F ind mono
    have b := ih G (fun _ => ind _) (fun j T => by unfold G; rw [insert_comm];exact mono _ _)
    have nn : ∀ T, 0 ≤ F T := fun T => by rcases ind T with d|d <;> simp [d]
    have x := bernPositive S hp.1 hp.2 nn
    have y := bernPositive S hq.1 hq.2 nn
    have d : bernOver S p F ≤ bernOver S p G := bernMono S hp.1 hp.2 fun T _ => mono _ _
    have e : bernOver S q F ≤ bernOver S q G := bernMono S hq.1 hq.2 fun T _ => mono _ _
    have h := mul_le_of_le_one_right hp.1 hq.2
    rw [bernInsert hi,bernInsert hi,bernInsert hi]
    change (1-p*q)*bernOver S (p*q) F + p*q*bernOver S (p*q) G ≤
      ((1-p)*bernOver S p F+p*bernOver S p G)*((1-q)*bernOver S q F+q*bernOver S q G)
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr (h.trans hp.2)),
      mul_le_mul_of_nonneg_left b (mul_nonneg hp.1 hq.1),
      mul_le_mul_of_nonneg_left d (mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hq.2)) y),
      mul_le_mul_of_nonneg_left e (mul_nonneg (mul_nonneg hq.1 (sub_nonneg.mpr hp.2)) x)]

theorem thinningPower (S : Finset α) (F : Finset α → ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (ind : ∀ T, F T = 0 ∨ F T = 1)
    (mono : ∀ i T, F T ≤ F (insert i T)) (k : ℕ) :
    bernOver S (p^k) F ≤ (bernOver S p F)^k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    apply le_trans _ (bernConst S 1 1).le
    exact bernMono S (by norm_num) le_rfl fun T _ => by rcases ind T with d|d <;> simp [d]
  | succ k ih =>
    rw [pow_succ,pow_succ]
    have nn : ∀ T, 0 ≤ F T := fun T => by rcases ind T with d|d <;> simp [d]
    exact (thinningProduct S F ⟨pow_nonneg hp.1 _,pow_le_one₀ hp.1 hp.2⟩ hp ind mono).trans
      (mul_le_mul_of_nonneg_right ih (bernPositive S hp.1 hp.2 nn))

universe u
variable {K : Type u} [Field K] {n : ℕ}

theorem nullityJump (L : Parent K n) (i : Fin n) (T : Finset (Fin n)) :
    nullity L T ≤ nullity L (insert i T) ∧ nullity L (insert i T) ≤ nullity L T+1 := by
  refine ⟨nullityInsert _ _ _,?_⟩
  have h : slotSpan L T ≤ slotSpan L (insert i T) := by rw [spanInsert];exact le_sup_right
  have a : ((insert i T).card:ℝ) ≤ T.card+1 := by exact_mod_cast card_insert_le i T
  unfold nullity
  linarith [dim_mono h]

theorem failedMean (L : Parent K n) (fail : ¬Test2 L) :
    forcedMean L ∅ (49/200) < 21*log ((n:ℝ)+1) := by
  have a := smallerRate univ (nullity L) (p:=49/100) (q:=49/200) (u:=log 2)
    ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩ (by linarith [Real.log_two_gt_d9])
    (by rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2)];norm_num) (nullityJump L)
  have he : (fun T => exp (-log 2*nullity L T)) = fun T => (2:ℝ)^(-nullity L T) := by
    funext T
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    ring_nf
  rw [he] at a
  have h : ((n:ℝ)+1)^(-14:ℤ) < exp (-log 2*forcedMean L ∅ (49/200)) := by
    apply (lt_of_not_ge fail).trans_le
    simpa [bernOver,bernWeight,forcedMean] using a
  have g := Real.log_lt_log (by positivity) h
  rw [Real.log_zpow,Real.log_exp] at g
  push_cast at g
  have hl : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by simp)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ log 2 by linarith [Real.log_two_gt_d9])
  linarith only [g,hl,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hl]

theorem failedWidth {x : ℝ} (a : SampleScale n x) (L : Parent K n) (fail : ¬Test2 L) :
    (n:ℝ)/10 < dim (slotSpan L univ) := by
  have le : bernOver univ (49/200) (fun T : Finset (Fin n) => (T.card:ℝ)) ≤
      bernOver univ (49/200) (fun T => nullity L T+dim (slotSpan L univ)) := by
    apply bernMono univ (by norm_num) (by norm_num)
    intro T ht
    have h : slotSpan L T ≤ slotSpan L univ :=
      Submodule.span_mono (Set.image_mono (show (T:Set (Fin n)) ⊆ (univ:Finset (Fin n)) from ht))
    unfold nullity
    linarith [dim_mono h]
  rw [bernSize,card_univ,Fintype.card_fin,bernAdd,bernConst] at le
  have hm : bernOver univ (49/200) (nullity L) < 21*log ((n:ℝ)+1) := by
    simpa [forcedMean,bernOver,bernWeight] using failedMean L fail
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := a.head.1;omega)
  have g := a.logHuge
  have h : 8000 < log ((n:ℝ)+1) := g.trans_le (Real.log_le_log hn (by linarith))
  have hg := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ log ((n:ℝ)+1))
  rw [exp_log (by positivity)] at hg
  nlinarith only [hm,hg,h,le]

theorem fixedLoss (L : Parent K n) {k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (hk : 0 < k) :
    binEvent n p (k ≤ ·) * totalMean L ∅ k ≤ forcedMean L ∅ p := by
  rw [bernForced,bernLayers,compl_empty]
  have hg : (univ : Finset (Fin n)).card = n := by simp
  rw [hg,binEvent,sum_mul]
  apply sum_le_sum
  intro j hj
  have ha := sub_nonneg.mpr hq
  split
  · next h =>
      have h' : j ≤ (∅ : Finset (Fin n))ᶜ.card := by simpa using Nat.le_of_lt_succ (mem_range.mp hj)
      have g := totalMono L ∅ hk h h'
      rw [totalMean,compl_empty] at g
      exact mul_le_mul_of_nonneg_left g (by positivity)
  · rw [zero_mul]
    exact mul_nonneg (by positivity) (div_nonneg (sum_nonneg fun _ _ => nullityNonneg _ _) (by positivity))

theorem failedFixed (L : Parent K n) (fail : ¬Test2 L) (hn : 2 ≤ n) :
    totalMean L ∅ (n/32) ≤ 210*log n := by
  have hl : log ((n:ℝ)+1) ≤ 2*log n := by
    have a : (2:ℝ) ≤ n := by exact_mod_cast hn
    rw [← Nat.cast_ofNat (n:=2) (R:=ℝ),← Real.log_pow]
    exact Real.log_le_log (by positivity) (by nlinarith)
  by_cases hk : 0 < n/32
  · have g := bernTailLower (univ : Finset (Fin n)) (49/200) (by norm_num) (by norm_num) (n/32)
    rw [card_univ,Fintype.card_fin] at g
    have h : (↑(n/32:ℕ):ℝ)*32 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 32
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have a : 1/5 ≤ binEvent n (49/200) (n/32 ≤ ·) := by
      apply le_of_mul_le_mul_left _ hp
      linarith
    have b := fixedLoss L (p:=49/200) (by norm_num) (by norm_num) hk
    have d : 0 ≤ totalMean L ∅ (n/32) :=
      div_nonneg (sum_nonneg fun _ _ => nullityNonneg _ _) (by positivity)
    linarith only [hl,b,failedMean L fail,mul_le_mul_of_nonneg_right a d]
  · have h : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    rw [show n/32=0 by omega]
    have g := (defectConvex L ∅).2
    have u : nullity L ∅ = 0 := by
      unfold nullity slotSpan
      rw [coe_empty, Set.image_empty,Submodule.span_empty]
      simp [dim]
    rw [defectMean,u,sub_zero] at g
    rw [g]
    positivity

theorem coarseFailure {x : ℝ} (a : SampleScale n x) (L : Parent K n) (fail : ¬Test2 L) :
    (n:ℝ)/10 < dim (slotSpan L univ) ∧ totalMean L ∅ (n/32) ≤ 210*log n :=
  ⟨failedWidth a L fail,failedFixed L fail a.head.1⟩
