module

public import PermExit1P2.ReadTree
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

variable {α : Type} [DecidableEq α]

def bernOver (S : Finset α) (p : ℝ) (F : Finset α → ℝ) :=
  ∑ T ∈ S.powerset, p^T.card*(1-p)^(S.card-T.card)*F T

theorem bernInsert {S : Finset α} {i : α} (hi : i ∉ S) (p : ℝ) (F : Finset α → ℝ) :
    bernOver (insert i S) p F = (1-p)*bernOver S p F +
      p*bernOver S p (fun T => F (insert i T)) := by
  unfold bernOver
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro T ht
    have h := card_le_card (mem_powerset.mp ht)
    rw [card_insert_of_notMem hi,show S.card+1-T.card=S.card-T.card+1 by omega,pow_succ]
    ring
  · apply sum_congr rfl
    intro T ht
    have h : i ∉ T := fun e => hi (mem_powerset.mp ht e)
    rw [card_insert_of_notMem hi,card_insert_of_notMem h,Nat.add_sub_add_right,pow_succ]
    ring

omit [DecidableEq α] in
theorem bernLayers (S : Finset α) (p : ℝ) (F : Finset α → ℝ) :
    bernOver S p F = ∑ k ∈ range (S.card+1),
      (S.card.choose k:ℝ)*p^k*(1-p)^(S.card-k)*fixedMean S F k := by
  rw [bernOver,powerset_card_disjiUnion]
  erw [sum_disjiUnion]
  apply sum_congr rfl
  intro k hk
  have hp : 0 < (S.card.choose k:ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))
  calc
    _ = ∑ T ∈ S.powersetCard k, p^k*(1-p)^(S.card-k)*F T := by
      apply sum_congr rfl
      intro T ht
      rw [(mem_powersetCard.mp ht).2]
    _ = _ := by
      rw [← mul_sum, fixedMean]
      field_simp

omit [DecidableEq α] in
theorem bernTail (S : Finset α) (p : ℝ) (k : ℕ) :
    bernOver S p (fun T => if k ≤ T.card then 1 else 0) =
      binEvent S.card p (k ≤ ·) := by
  unfold bernOver binEvent
  rw [sum_powerset_apply_card (fun m => p^m*(1-p)^(S.card-m)*(if k ≤ m then 1 else 0))]
  apply sum_congr rfl
  intro i _
  rw [nsmul_eq_mul]
  split <;> ring

theorem bernTailMonotone {S T : Finset α} (hst : S ⊆ T) {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (k : ℕ) :
    binEvent S.card p (k ≤ ·) ≤ binEvent T.card p (k ≤ ·) := by
  rw [← bernTail,← bernTail,← union_sdiff_of_subset hst]
  generalize T \ S = V
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    rw [union_insert]
    by_cases h : i ∈ S ∪ V
    · rwa [insert_eq_of_mem h]
    rw [bernInsert h]
    let F := fun W : Finset α => if k ≤ W.card then (1:ℝ) else 0
    have d : bernOver (S ∪ V) p F ≤ bernOver (S ∪ V) p (fun W => F (insert i W)) := by
      apply sum_le_sum
      intro W _
      have hg := sub_nonneg.mpr hq
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp only [F]
      have hc := card_le_card (subset_insert i W)
      by_cases z : k ≤ W.card
      · rw [ite_eq_left z,ite_eq_left (z.trans hc)]
      · rw [ite_eq_right z]
        split <;> norm_num
    apply ih.trans
    unfold F at d
    linarith only [mul_le_mul_of_nonneg_left d hp]

universe u
variable {K : Type u} [Field K] {n : ℕ}

theorem bernForced (L : Parent K n) (R : Finset (Fin n)) (p : ℝ) :
    forcedMean L R p = bernOver Rᶜ p (fun T => nullity L (R ∪ T)) := by
  have eq : forcedMean L R p = bernOver (R ∪ Rᶜ) p (fun T => nullity L (R ∪ T)) := by
    simp [bernOver,forcedMean,bernWeight]
  rw [eq]
  suffices h : ∀ V ⊆ R, bernOver (V ∪ Rᶜ) p (fun T => nullity L (R ∪ T)) =
      bernOver Rᶜ p (fun T => nullity L (R ∪ T)) from h R (Subset.refl _)
  intro V
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    intro h
    have hg : i ∈ R := h (mem_insert_self _ _)
    have hz : i ∉ V ∪ Rᶜ := by simp [hi,hg]
    rw [insert_union,bernInsert hz]
    have he : (fun T => nullity L (R ∪ insert i T)) = fun T => nullity L (R ∪ T) := by
      funext T
      rw [union_insert,insert_eq_of_mem (mem_union_left _ hg)]
    rw [he, ih ((subset_insert i V).trans h)]
    ring

theorem totalMono (L : Parent K n) (R : Finset (Fin n)) {k j : ℕ} (hk : 0 < k)
    (hkj : k ≤ j) (hj : j ≤ Rᶜ.card) : totalMean L R k ≤ totalMean L R j := by
  obtain ⟨a,b⟩ := defectConvex L R
  have e := a.ratio b hk hkj hj
  have h1 := a.ratio b (show 0 < 1 by decide) hk (hkj.trans hj)
  have h2 := zeroSiteCount L R (hk.trans_le (hkj.trans hj))
  have h3 : 0 ≤ defectMean L R 1 := nonneg_of_mul_nonneg_right
    ((Nat.cast_nonneg _).trans h2) (by exact_mod_cast hk.trans_le (hkj.trans hj))
  have h4 := (div_nonneg h3 (by norm_num : (0:ℝ) ≤ (↑(1:ℕ):ℝ))).trans h1
  have h5 : 0 ≤ defectMean L R k :=
    by simpa using (le_div_iff₀ (by positivity : (0:ℝ) < k)).mp h4
  have g : (0:ℝ) < j := by exact_mod_cast hk.trans_le hkj
  rw [div_le_div_iff₀ (by positivity) g] at e
  have d := mul_le_mul_of_nonneg_left (by exact_mod_cast hkj : (k:ℝ) ≤ j) h5
  have c := le_of_mul_le_mul_right (d.trans e) (by positivity : (0:ℝ) < k)
  unfold defectMean at c
  linarith

theorem reserveMean (L : Parent K n) (R : Finset (Fin n)) (p : ℝ) (hp : 0 ≤ p)
    (hq : p ≤ 1) {k t : ℕ} (hk : 0 < k) (ht : R.card ≤ t)
    (tail : 1/2 ≤ binEvent (n-t) p (k ≤ ·)) :
    totalMean L R k ≤ 2*forcedMean L R p := by
  obtain ⟨S, hs,he⟩ := exists_subset_card_eq
    (show n-t ≤ Rᶜ.card by rw [card_compl,Fintype.card_fin];omega)
  rw [← he] at tail
  have g := tail.trans (bernTailMonotone hs hp hq k)
  have nn : ∀ j, 0 ≤ totalMean L R j := by
    intro j
    exact div_nonneg (sum_nonneg fun _ _ => nullityNonneg _ _) (by positivity)
  have e : binEvent Rᶜ.card p (k ≤ ·) * totalMean L R k ≤ forcedMean L R p := by
    rw [bernForced,bernLayers,binEvent,sum_mul]
    apply sum_le_sum
    intro j hj
    have ha := sub_nonneg.mpr hq
    split
    next h =>
      exact mul_le_mul_of_nonneg_left (totalMono L R hk h (Nat.le_of_lt_succ (mem_range.mp hj)))
        (by positivity)
    next =>
      rw [zero_mul]
      exact mul_nonneg (by positivity) (nn j)
  linarith only [e,mul_le_mul_of_nonneg_right g (nn k)]
