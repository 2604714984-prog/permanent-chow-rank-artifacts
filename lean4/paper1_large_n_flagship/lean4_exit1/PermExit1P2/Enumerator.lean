module

public import PermExit1P2.Encounter

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

def extra (L : Parent K n) (H T : Finset (Fin n)) :=
  ⌊nullity L (H ∪ T) - nullity L H⌋₊

theorem extraCast (L : Parent K n) (H T : Finset (Fin n)) :
    (extra L H T:ℝ) = nullity L (H ∪ T) - nullity L H := by
  have e := nullityMono L (subset_union_left (s₁:=H) (s₂:=T))
  unfold extra nullity dim at *
  have a : (finrank K (slotSpan L (H ∪ T)):ℝ)+H.card ≤ (H ∪ T).card+
      (finrank K (slotSpan L H):ℝ) := by linarith
  have b := Nat.cast_sub (R:=ℝ) (show finrank K (slotSpan L (H ∪ T))+H.card ≤
      (H ∪ T).card+finrank K (slotSpan L H) by exact_mod_cast a)
  push_cast at b
  rw [show ((H ∪ T).card:ℝ)-finrank K (slotSpan L (H ∪ T))-
      (H.card-finrank K (slotSpan L H):ℝ) = _ from
    (by linarith only [b] : _ = (↑((H ∪ T).card+finrank K (slotSpan L H)-
      (finrank K (slotSpan L (H ∪ T))+H.card)):ℝ)),Nat.floor_natCast]

def enumerator (L : Parent K n) (H S : Finset (Fin n)) (p z : ℝ) :=
  bernOver S p (fun T => z^extra L H T)

theorem extraSplit (L : Parent K n) (H T : Finset (Fin n)) (i : Fin n) :
    extra L H (insert i T) = extra L (insert i H) T + extra L H {i} := by
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_add,extraCast,extraCast,extraCast,union_singleton,insert_union,union_insert]
  ring

theorem enumSplit (L : Parent K n) (H S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (p z : ℝ) :
    enumerator L H (insert i S) p z =
      (1-p)*enumerator L H S p z + p*z^extra L H {i}*enumerator L (insert i H) S p z := by
  unfold enumerator
  rw [bernInsert hi,mul_assoc p]
  congr 2
  rw [bernOver,bernOver,mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [extraSplit,pow_add]
  ring

theorem closedSpan (L : Parent K n) (H : Finset (Fin n)) (i : Fin n)
    (h : L i ∈ slotSpan L H) (hi : i ∉ H) :
    nullity L (insert i H) = nullity L H + 1 := by
  unfold nullity
  rw [spanInsert,sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr h),
    card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
  ring

theorem enumClosed (L : Parent K n) (H S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (hn : i ∉ H) (h : L i ∈ slotSpan L H) (p z : ℝ) (eq : 1-p+p*z=p) :
    enumerator L H (insert i S) p z = p * enumerator L (insert i H) S p z := by
  have he : extra L H {i} = 1 := by
    apply Nat.cast_injective (R:=ℝ)
    rw [extraCast,union_singleton,closedSpan L H i h hn]
    push_cast
    ring
  have g : enumerator L H S p z = enumerator L (insert i H) S p z := by
    apply sum_congr rfl
    intro T ht
    have h₁ : i ∉ H ∪ T := by simp [hn,show i ∉ T from fun e => hi (mem_powerset.mp ht e)]
    have h₂ : L i ∈ slotSpan L (H ∪ T) :=
      (span_mono (Set.image_mono (show (H:Set (Fin n)) ⊆ (↑(H ∪ T):Set (Fin n)) from
        subset_union_left)) : slotSpan L H ≤ slotSpan L (H ∪ T)) h
    have a : extra L H T = extra L (insert i H) T := by
      apply Nat.cast_injective (R:=ℝ)
      rw [extraCast,extraCast,insert_union,closedSpan L _ i h₂ h₁,closedSpan L H i h hn]
      ring
    dsimp only
    rw [a]
  rw [enumSplit L H S i hi,he,pow_one,g,← add_mul,eq]

theorem enumFree (L : Parent K n) (H S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (h : L i ∉ slotSpan L H) (p z : ℝ) :
    enumerator L H (insert i S) p z =
      (1-p)*enumerator L H S p z + p*enumerator L (insert i H) S p z := by
  have he : extra L H {i} = 0 := by
    apply Nat.cast_injective (R:=ℝ)
    rw [extraCast,union_singleton,nullityFree L H i h,sub_self,Nat.cast_zero]
  rw [enumSplit L H S i hi,he,pow_zero,mul_one]

theorem enumFloor (L : Parent K n) (H S : Finset (Fin n)) (hs : Disjoint S H)
    {p z : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (eq : 1-p+p*z=p) :
    p^S.card ≤ enumerator L H S p z := by
  induction S using Finset.induction_on generalizing H with
  | empty => simp [enumerator,bernOver,extra]
  | @insert i S hi ih =>
    obtain ⟨hn,hd⟩ := disjoint_insert_left.mp hs
    have b := ih (insert i H) (disjoint_insert_right.mpr ⟨hi,hd⟩)
    rw [card_insert_of_notMem hi,pow_succ',mul_comm p]
    by_cases h : L i ∈ slotSpan L H
    · rw [enumClosed L H S i hi hn h p z eq,mul_comm p]
      exact mul_le_mul_of_nonneg_right b hp
    rw [enumFree L H S i hi h,mul_comm p]
    exact le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr hu)
      ((pow_nonneg hp _).trans (ih H hd))) (mul_le_mul_of_nonneg_right b hp)
