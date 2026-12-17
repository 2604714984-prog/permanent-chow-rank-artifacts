module

public import PermExit1P2.Scales
public import Mathlib.Data.Finset.Powerset

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

variable {α : Type} [DecidableEq α]

def fixedMean (S : Finset α) (F : Finset α → ℝ) (k : ℕ) :=
  (∑ T ∈ S.powersetCard k, F T) / S.card.choose k

theorem pinSum (S : Finset α) (F : Finset α → ℝ) (i : α) (hi : i ∈ S) (k : ℕ) :
    ∑ T ∈ (S.erase i).powersetCard k, F (insert i T) =
      ∑ T ∈ S.powersetCard (k+1) with i ∈ T, F T := by
  refine sum_bij' (fun T _ => insert i T) (fun T _ => T.erase i) ?_ ?_ ?_ ?_ ?_
  · intro T ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨he,hn⟩ := subset_erase.mp hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi he,
      by rw [card_insert_of_notMem hn,hc]⟩,mem_insert_self _ _⟩
  · intro T ht
    obtain ⟨ha,hb⟩ := mem_filter.mp ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
    exact mem_powersetCard.mpr ⟨erase_subset_erase i hs, by rw [card_erase_of_mem hb,hc];omega⟩
  · intro T ht
    exact erase_insert (subset_erase.mp (mem_powersetCard.mp ht).1).2
  · intro T ht
    exact insert_erase (mem_filter.mp ht).2
  · intros; rfl

theorem pinDen (m k : ℕ) (hm : 0 < m) :
    (m:ℝ)*((m-1).choose k:ℝ) = (m.choose (k+1):ℝ)*((k:ℝ)+1) := by
  have h := Nat.add_one_mul_choose_eq (m-1) k
  rw [Nat.sub_add_cancel hm] at h
  exact_mod_cast h

theorem averagePins (S : Finset α) (F : Finset α → ℝ) (k : ℕ) (hk : k < S.card) :
    ∑ i ∈ S, fixedMean (S.erase i) (fun T => F (insert i T)) k =
      S.card * fixedMean S F (k+1) := by
  have h := pinDen S.card k (by omega)
  have a : 0 < ((S.card-1).choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have b : 0 < (S.card.choose (k+1):ℝ) := by exact_mod_cast Nat.choose_pos hk
  calc
    _ = ∑ i ∈ S, (∑ T ∈ S.powersetCard (k+1), if i ∈ T then F T else 0) /
        ((S.card-1).choose k:ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [fixedMean, card_erase_of_mem hi, pinSum S F i hi, sum_filter]
    _ = ((∑ T ∈ S.powersetCard (k+1), F T)*((k:ℝ)+1))/((S.card-1).choose k:ℝ) := by
      simp only [div_eq_mul_inv]
      rw [← sum_mul, sum_comm, sum_mul (s := S.powersetCard (k+1)) (f := F)]
      congr 1
      refine sum_congr rfl fun T hT => ?_
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hT
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, hc, nsmul_eq_mul]
      push_cast
      ring
    _ = _ := by
      unfold fixedMean
      field_simp
      linarith only [congrArg (fun x => x*(∑ T ∈ S.powersetCard (k+1), F T)) h]

theorem pinBound (S : Finset α) (F : Finset α → ℝ) (k : ℕ) (hk : k < S.card)
    (hF : ∀ T, 0 ≤ F T) (i : α) (hi : i ∈ S) :
    ((k:ℝ)+1)*fixedMean (S.erase i) (fun T => F (insert i T)) k ≤
    S.card*fixedMean S F (k+1) := by
  have a : 0 < ((S.card-1).choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have b : 0 < (S.card.choose (k+1):ℝ) := by exact_mod_cast Nat.choose_pos hk
  unfold fixedMean
  rw [card_erase_of_mem hi, pinSum S F i hi, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ a b, mul_right_comm, mul_comm ((k:ℝ)+1), ← pinDen S.card k (by omega)]
  have g := sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun T => i ∈ T) (S.powersetCard (k+1))) (fun T _ _ => hF T)
  rw [mul_right_comm (S.card:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g (by positivity)) a.le

omit [DecidableEq α] in
theorem fixedOne (S : Finset α) (F : Finset α → ℝ) :
    fixedMean S F 1 = (∑ i ∈ S, F {i})/S.card := by
  simp [fixedMean,powersetCard_one]

def SuperPairs (S : Finset α) (F : Finset α → ℝ) :=
  ∀ T ⊆ S, ∀ i ∈ S, i ∉ T → ∀ j ∈ S, j ∉ T → j ≠ i →
    F (insert i T)+F (insert j T) ≤ F T + F (insert i (insert j T))

def DiscreteConvex (m : ℕ) (f : ℕ → ℝ) :=
  ∀ k, k+2 ≤ m → 2*f (k+1) ≤ f k+f (k+2)

theorem fixedConvex (S : Finset α) (F : Finset α → ℝ) (h : SuperPairs S F) :
    DiscreteConvex S.card (fixedMean S F) := by
  intro k
  induction k generalizing S F with
  | zero =>
    intro hs
    have hm : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    have hh : 0 < (S.card:ℝ)-1 := by linarith [show (1:ℝ) < S.card by exact_mod_cast (show 1 < S.card by omega)]
    have g : ∀ i ∈ S, ((S.card:ℝ)-1)*F {i} + (S.card*fixedMean S F 1-F {i}) ≤
        ((S.card:ℝ)-1)*F ∅ + ((S.card:ℝ)-1)*fixedMean (S.erase i) (fun T => F (insert i T)) 1 := by
      intro i hi
      have e := sum_le_sum (s := S.erase i) (fun j hj =>
        h ∅ (empty_subset _) i hi (notMem_empty _) j (mem_erase.mp hj).2
          (notMem_empty _) (mem_erase.mp hj).1)
      simp only [insert_empty_eq, sum_add_distrib, sum_const, nsmul_eq_mul,card_erase_of_mem hi,
        Nat.cast_sub (show 1 ≤ S.card by omega),Nat.cast_one] at e
      rw [fixedOne, fixedOne, mul_div_cancel₀ _ hm.ne', card_erase_of_mem hi,
        Nat.cast_sub (show 1 ≤ S.card by omega),Nat.cast_one,mul_div_cancel₀ _ hh.ne']
      rw [sum_erase_eq_sub hi] at e
      exact e
    have e := sum_le_sum g
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
      sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, averagePins S F 1 (by omega)] at e
    have e₁ : ∑ i ∈ S, F {i} = S.card*fixedMean S F 1 := by rw [fixedOne, mul_div_cancel₀ _ hm.ne']
    have e₀ : fixedMean S F 0 = F ∅ := by simp [fixedMean]
    rw [e₁] at e
    rw [e₀]
    apply le_of_mul_le_mul_left _ (mul_pos hm hh)
    norm_num at e ⊢
    linarith
  | succ k ih =>
    intro hs
    have g := sum_le_sum (s := S) fun i hi =>
      ih (S.erase i) (fun T => F (insert i T)) (by
        intro T hT a ha na b hb nb hba
        obtain ⟨ai,as'⟩ := mem_erase.mp ha
        obtain ⟨bi,bs⟩ := mem_erase.mp hb
        have e := h (insert i T) (insert_subset hi (subset_erase.mp hT).1)
          a as' (by simp [ai,na]) b bs (by simp [bi,nb]) hba
        simpa only [insert_comm i a,insert_comm i b] using e)
        (by rw [card_erase_of_mem hi];omega)
    rw [← mul_sum,sum_add_distrib,averagePins S F _ (by omega),averagePins S F _ (by omega),
      averagePins S F _ (by omega)] at g
    have hm : 0 < (S.card:ℝ) := by exact_mod_cast (show 0 < S.card by omega)
    apply le_of_mul_le_mul_left _ hm
    linarith

theorem DiscreteConvex.ratio {m : ℕ} {f : ℕ → ℝ} (h : DiscreteConvex m f)
    (hz : f 0 = 0) {q M : ℕ} (hq : 0 < q) (hl : q ≤ M) (hm : M ≤ m) :
    f q/q ≤ f M/M := by
  have step : ∀ k : ℕ, 0 < k → k+1 ≤ m → f k ≤ k*(f (k+1)-f k) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro _ hk
      have e := h k hk
      push_cast
      by_cases a : k = 0
      · subst k; norm_num at *; linarith
      have b := ih (by omega) (by omega)
      nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) k)]
  induction M, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    apply (ih (by omega)).trans
    have : 0 < k := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith [step k (by omega) hm]
