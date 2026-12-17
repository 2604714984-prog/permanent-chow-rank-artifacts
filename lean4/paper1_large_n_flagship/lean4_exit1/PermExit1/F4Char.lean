module

public import PermExit1.F4Core

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_Chi.Char
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def chi (K : Type u) [Field K] (A : Finset (Fin n)) (s : SigmaN n) := ∏ i ∈ A, rowSign K s i

theorem flip_chi (K : Type u) [Field K] (A : Finset (Fin n)) (i : Fin n) (hi : i.val ≠ 0)
    (s : SigmaN n) :
    chi K A (flipRow i s) = (if i ∈ A then -1 else 1) * chi K A s := by
  simp only [chi, rowSign_flip, ite_eq_right hi, one_mul, prod_mul_distrib, prod_ite_eq']

theorem orthogonal (K : Type u) [Field K] [CharZero K] (n3 : 3 ≤ n)
    (A B : Finset (Fin n)) (ha : (⟨0,by omega⟩ : Fin n) ∉ A ∧ (⟨0,by omega⟩ : Fin n) ∉ B) :
    ∑ s, chi K A s * chi K B s = if A = B then (G n : K) else 0 := by
  split
  · subst B
    simp only [chi, ← prod_mul_distrib, rowSign_sq, prod_const_one, sum_const, card_univ,
      sigmaCard n (by omega), nsmul_eq_mul, mul_one, G]
  · rename_i h
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ A ↔ i ∈ B) := by
      by_contra! hh
      exact h (Finset.ext hh)
    have hn : i.val ≠ 0 := by
      intro he
      rw [show i = ⟨0,Nat.lt_of_lt_of_le (by decide : 0 < 3) n3⟩ from Fin.ext he] at hi
      exact hi (iff_of_false ha.1 ha.2)
    have e := Equiv.sum_comp (flipRow_involutive i).toPerm (fun s => chi K A s * chi K B s)
    change ∑ s, chi K A (flipRow i s) * chi K B (flipRow i s) = _ at e
    by_cases a : i ∈ A
    · have b : i ∉ B := fun b => hi (iff_of_true a b)
      simp only [flip_chi K _ i hn, a,b, ↓reduceIte, one_mul, neg_mul,
        sum_neg_distrib] at e
      exact neg_eq_self.mp e
    · have b : i ∈ B := by by_contra hb; exact hi (iff_of_false a hb)
      simp only [flip_chi K _ i hn, a,b, ↓reduceIte, one_mul, neg_one_mul, mul_neg,
        sum_neg_distrib] at e
      exact neg_eq_self.mp e

def rowCounts {m : ℕ} (w : Fin m → Fin n) (i : Fin n) := ∑ j, if w j = i then 1 else 0

theorem counts_realize {m : ℕ} (a : Fin n → ℕ) (ha : ∑ i, a i = m) :
    ∃ w : Fin m → Fin n, rowCounts w = a := by
  let e : (Σ i, Fin (a i)) ≃ Fin m :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, ha])
  refine ⟨fun j => (e.symm j).1, funext fun i => ?_⟩
  unfold rowCounts
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  simp

def eraseFirst (z : Fin n) (A : {S : Finset (Fin n) // S.card % 2 = 0}) :
    {S : Finset (Fin n) // z ∉ S} := ⟨A.val.erase z, notMem_erase _ _⟩

theorem erase_bijective (z : Fin n) : Function.Bijective (eraseFirst z) := by
  have h (A : {S : Finset (Fin n) // S.card % 2 = 0}) :
      A.val = if (A.val.erase z).card % 2 = 0 then A.val.erase z else insert z (A.val.erase z) := by
    by_cases hz : z ∈ A.val
    · have h₁ := card_pos.mpr ⟨_,hz⟩
      have h₂ := A.property
      rw [ite_eq_right (by rw [card_erase_of_mem hz]; omega), insert_erase hz]
    · simp [erase_eq_of_notMem hz,A.property]
  constructor
  · intro A B he
    have he' : A.val.erase z = B.val.erase z := congrArg Subtype.val he
    apply Subtype.ext
    exact (h A).trans (by rw [he']; exact (h B).symm)
  · rintro ⟨A,hA⟩
    by_cases he : A.card % 2 = 0
    · exact ⟨⟨A,he⟩,Subtype.ext (erase_eq_of_notMem hA)⟩
    · exact ⟨⟨insert z A,by rw [card_insert_of_notMem hA]; omega⟩,Subtype.ext (erase_insert hA)⟩

theorem count_word (K : Type u) [Field K] {m : ℕ} (w : Fin m → Fin n) (s : SigmaN n) :
    ∏ j, rowSign K s (w j) = ∏ i, rowSign K s i ^ rowCounts w i := by
  simp only [rowCounts, ← prod_pow_eq_pow_sum]
  rw [prod_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin m)))]
  simp [apply_ite]

theorem sign_first (K : Type u) [Field K] (s : SigmaN n) (z : Fin n) (hz : z.val = 0) :
    rowSign K s z = 1 := by simp [rowSign, s.property z hz]

theorem word_indices (K : Type u) [Field K] (n3 : 3 ≤ n) :
    let z : Fin n := ⟨0,by omega⟩
    Function.Bijective (eraseFirst z) ∧
    (∀ a : Fin n → ℕ, ∑ i, a i = n → ∃ w : Fin n → Fin n, rowCounts w = a) ∧
    Set.range (fun w : Fin (n-2) → Fin n => fun s => ∏ j, rowSign K s (w j)) =
      {f | ∃ A : Finset (Fin n), z ∉ A ∧ A ≠ univ.erase z ∧ f = chi K A} := by
  intro z
  refine ⟨erase_bijective _, counts_realize, Set.ext fun f => ?_⟩
  constructor
  · rintro ⟨w,rfl⟩
    let A := univ.filter fun i => i ≠ z ∧ rowCounts w i % 2 = 1
    have hm (i) : i ∈ A ↔ i ≠ z ∧ rowCounts w i % 2 = 1 := by simp [A]
    have hsub : A ⊆ univ.image w := by
      intro i hi
      by_contra h
      have he : ∀ j, w j ≠ i := by simpa using h
      have := ((hm i).mp hi).2
      simp [rowCounts, he] at this
    have hc := (card_le_card hsub).trans card_image_le
    rw [card_univ,Fintype.card_fin] at hc
    refine ⟨A,by simp [hm],fun he => ?_,funext fun s => ?_⟩
    · rw [he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hc
      omega
    dsimp only
    unfold A
    rw [count_word,chi,prod_filter]
    refine prod_congr rfl fun i _ => ?_
    have hp : rowSign K s i ^ rowCounts w i = rowSign K s i ^ (rowCounts w i % 2) := by
      conv_lhs => rw [← Nat.mod_add_div (rowCounts w i) 2, pow_add, pow_mul,
        pow_two,rowSign_sq,one_pow,mul_one]
    rw [hp]
    by_cases h : i = z
    · subst i; simp [sign_first K s z rfl]
    rcases Nat.mod_two_eq_zero_or_one (rowCounts w i) with hh | hh <;> simp [h,hh]
  · rintro ⟨A,hz,hn,rfl⟩
    have hc : A.card ≤ n-2 := by
      have hl := card_lt_card (show A ⊂ univ.erase z from
        ⟨fun i hi => mem_erase.mpr ⟨fun e => hz (e ▸ hi),mem_univ _⟩,
         fun h => hn (Subset.antisymm (fun i hi => mem_erase.mpr
            ⟨fun e => hz (e ▸ hi),mem_univ _⟩) h)⟩)
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hl
      omega
    let a := fun i => (if i ∈ A then 1 else 0 : ℕ) + if i = z then n-2-A.card else 0
    have ha : ∑ i, a i = n-2 := by simp [a,sum_add_distrib,Nat.add_sub_of_le hc]
    obtain ⟨w,hw⟩ := counts_realize _ ha
    refine ⟨w,funext fun s => ?_⟩
    dsimp only
    rw [count_word, hw]
    have he (i) : rowSign K s i ^ a i = if i ∈ A then rowSign K s i else 1 := by
      by_cases h : i = z
      · subst i; simp [sign_first K s z rfl]
      by_cases hi : i ∈ A <;> simp [a,h,hi]
    simp_rw [he, ← prod_filter]
    simp [chi]

theorem words (K : Type u) [Field K] [CharZero K] (n3 : 3 ≤ n) :
    let z : Fin n := ⟨0,by omega⟩
    Function.Bijective (eraseFirst z) ∧
    (∀ a : Fin n → ℕ, ∑ i, a i = n → ∃ w : Fin n → Fin n, rowCounts w = a) ∧
    Set.range (fun w : Fin (n-2) → Fin n => fun s => ∏ j, rowSign K s (w j)) =
      {f | ∃ A : Finset (Fin n), z ∉ A ∧ f = chi K A} \ {chi K (univ.erase z)} := by
  intro z
  obtain ⟨he,hw,hc⟩ := word_indices K n3
  refine ⟨he,hw,hc.trans ?_⟩
  ext f
  constructor
  · rintro ⟨A,ha,hne,rfl⟩
    refine ⟨⟨A,ha,rfl⟩,?_⟩
    intro eq
    change chi K A = chi K (univ.erase z) at eq
    have h₁ := orthogonal K n3 A (univ.erase z) ⟨ha,notMem_erase _ _⟩
    have h₂ := orthogonal K n3 A A ⟨ha,ha⟩
    rw [ite_eq_right hne,← eq] at h₁
    rw [ite_eq_left rfl,h₁] at h₂
    exact (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) : (G n : K) ≠ 0) h₂.symm
  · rintro ⟨⟨A,ha,rfl⟩,hne⟩
    exact ⟨A,ha,fun h => hne (congrArg (chi K) h),rfl⟩

end PermExit1.F4_Chi.Char
