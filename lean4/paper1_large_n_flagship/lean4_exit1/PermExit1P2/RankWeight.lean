module

public import PermExit1P2.Enumerator

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

theorem rankWeight (L : Parent K n) (H S : Finset (Fin n)) (hs : Disjoint S H)
    {p z : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (eq : 1-p+p*z=p)
    {k : ℕ} {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (C : ColumnSystem L H S k V) :
    (1-p)^k*p^(S.card-k)*finrank K V ≤ enumerator L H S p z := by
  induction S using Finset.induction_on generalizing H k V with
  | empty =>
    apply le_trans _ (enumFloor L H ∅ hs hp hu eq)
    have a := C.cap
    rw [card_empty,Nat.zero_sub,pow_zero,mul_one]
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (sub_nonneg.mpr hu) (by linarith))).trans
      (a.trans (by rw [card_empty]; exact_mod_cast Nat.choose_le_two_pow 0 k))
  | @insert i S hi ih =>
    obtain ⟨hn,hd⟩ := disjoint_insert_left.mp hs
    have ht : Disjoint S (insert i H) := disjoint_insert_right.mpr ⟨hi,hd⟩
    have b := ih (insert i H) ht (by simpa only [erase_insert hi] using C.miss i (mem_insert_self _ _) : ColumnSystem L (insert i H) S k (C.cut i))

    have h₀ := sub_nonneg.mpr hu
    have u := enumFloor L H S hd hp hu eq
    have l := enumFloor L (insert i H) S ht hp hu eq
    have a : (1-p)^(k)*p^((insert i S).card-k)*dim (C.cut i) ≤
        p * enumerator L (insert i H) S p z := by
      by_cases hk : k ≤ S.card
      · rw [card_insert_of_notMem hi,show S.card+1-k=S.card-k+1 by omega,pow_succ]
        unfold dim
        linarith only [mul_le_mul_of_nonneg_left b hp]
      have g := (C.miss i (mem_insert_self _ _)).cap
      rw [erase_insert hi,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero] at g
      have hh : dim (C.cut i) = 0 := le_antisymm g (by unfold dim;positivity)
      rw [hh,mul_zero]
      exact mul_nonneg hp ((pow_nonneg hp _).trans l)
    by_cases h : L i ∈ slotSpan L H
    · rw [enumClosed L H S i hi hn h p z eq,← C.fullCut i (C.closed i (mem_insert_self _ _) h)]
      exact a
    rw [enumFree L H S i hi h]
    cases k with
    | zero =>
      rw [← C.fullCut i (fun v T _ hc => by omega)]
      exact le_add_of_nonneg_of_le (mul_nonneg h₀ ((pow_nonneg hp _).trans u)) a
    | succ k =>
      obtain ⟨Y,hY⟩ := (C.cut i).exists_isCompl
      have g := ih H hd (by simpa only [erase_insert hi] using C.hit i (mem_insert_self _ _) Y hY : ColumnSystem L H S k Y)

      rw [C.dims i Y hY,mul_add]
      refine add_le_add ?_ a
      rw [card_insert_of_notMem hi,Nat.add_sub_add_right,pow_succ]
      unfold dim
      linarith only [mul_le_mul_of_nonneg_left g h₀]

theorem enumMoment (L : Parent K n) {p z : ℝ} (hp : 49/100 ≤ p) (hu : p ≤ 1)
    (hz : |z| ≤ 1/2) :
    enumerator L ∅ univ p z ≤
    ∑ S : Finset (Fin n), bernWeight (49/100) S * (2:ℝ)^(-nullity L S) := by
  let F := fun S => -((2:ℝ)^(-nullity L S))
  have h : ∀ i T, F T ≤ F (insert i T) := fun i T =>
    neg_le_neg (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (nullityInsert _ _ _)))
  have a := bernRateMono univ F (by exact h) (by norm_num) hp hu
  unfold F bernOver at a
  simp only [mul_neg,sum_neg_distrib,neg_le_neg_iff] at a
  refine le_trans ?_ (a.trans_eq (by simp [bernWeight]))
  apply bernMono _ (by linarith) hu
  intro T _
  have b := extraCast L ∅ T
  have e : nullity L ∅ = 0 := by
    unfold nullity slotSpan
    rw [coe_empty,Set.image_empty,span_empty]
    simp [dim]
  rw [empty_union,e,sub_zero] at b
  rw [← b,Real.rpow_neg (by norm_num),Real.rpow_natCast,← inv_pow,← one_div]
  apply (le_abs_self _).trans
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hz _
