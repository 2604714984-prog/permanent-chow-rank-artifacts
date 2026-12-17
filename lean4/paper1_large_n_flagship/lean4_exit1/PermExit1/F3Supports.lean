module

public import PermExit1.F3Vanish

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Finset MvPolynomial

variable {K : Type*} [Field K] {n : ℕ} (L : Parent K n)

def sameAxis (a b : Cell n) : Prop := a.1 = b.1 ∨ a.2 = b.2

def noAxisCube : Prop := ∀ a b, sameAxis a b → slotMap L (X a ^ 2 * X b) = 0

def supportPair (a : Cell n) : Finset (Fin n) := by
  classical
  exact univ.filter fun i ↦ L i a ≠ 0

@[simp] theorem hit {a : Cell n} {i : Fin n} :
    i ∈ supportPair L a ↔ L i a ≠ 0 := by simp [supportPair]

theorem extraCell (q : Poly K n) (a : Cell n) (S : Finset (Fin n)) :
    slotMap L (q * X a) S = ∑ i ∈ S, L i a * slotMap L q (S.erase i) := by
  rw [slotMap_mul_X,sqMul_singleton _ _ (slotMap_support L (⟨X a, isHomogeneous_X K a⟩ : Op K n 1))]
  simp only [slotMap_X]

theorem twoCoeff (a b : Cell n) {i j : Fin n} (ij : i ≠ j) :
    slotMap L (X a * X b) {i,j} = L i b * L j a + L j b * L i a := by
  rw [extraCell]
  simp [ij,erase_insert_of_ne,slotMap_X]

theorem threeCoeff (a b c : Cell n) {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    slotMap L (X a * X b * X c) {i,j,k} =
      L i c * (L j b * L k a + L k b * L j a) +
      (L j c * (L i b * L k a + L k b * L i a) +
      L k c * (L i b * L j a + L j b * L i a)) := by
  rw [extraCell]
  simp [ij,ik,jk,erase_insert_of_ne,twoCoeff]

variable [CharZero K] {L}

theorem axisBound (h : noAxisCube L) {a b : Cell n} (ab : sameAxis a b) {i j : Fin n}
    (hi : i ∈ supportPair L a) (hj : j ∈ supportPair L a) (ij : i ≠ j) :
    supportPair L b ⊆ {i,j} := by
  intro k hk
  by_contra e
  simp only [mem_insert,mem_singleton,not_or] at e
  obtain ⟨ki,kj⟩ := e
  have eq (t) (ht : sameAxis a t) :
      L i t * (L j a * L k a + L k a * L j a) +
      (L j t * (L i a * L k a + L k a * L i a) +
       L k t * (L i a * L j a + L j a * L i a)) = 0 := by
    rw [← threeCoeff L a a t ij (Ne.symm ki) (Ne.symm kj),← pow_two,h a t ht]
    rfl
  simp only [hit] at hi hj hk
  have h0 : L k a = 0 := by
    by_contra hne
    apply (show (6:K) * L i a * L j a * L k a ≠ 0 from mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hi) hj) hne)
    linear_combination eq a (Or.inl rfl)
  have E := eq b ab
  rw [h0] at E
  apply (show (2:K) * L i a * L j a * L k b ≠ 0 from mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) hi) hj) hk)
  linear_combination E


/-- A relation of full support, and independence on every proper subset. -/
def MinimalDependent (L : Parent K n) (C : Finset (Fin n)) : Prop :=
  (∃ c : Fin n → K, (∀ i ∈ C, c i ≠ 0) ∧ ∀ a, ∑ i ∈ C, c i * L i a = 0) ∧
    ∀ A ⊂ C, ∀ c : Fin n → K, (∀ a, ∑ i ∈ A, c i * L i a = 0) → ∀ i ∈ A, c i = 0

variable {C A : Finset (Fin n)}

theorem coversAxis (h : noAxisCube L) {a b : Cell n}
    (ha : (supportPair L a).card = 2) (hab : sameAxis a b) :
    supportPair L b ⊆ supportPair L a := by
  obtain ⟨i,j,ij,e⟩ := card_eq_two.mp ha
  rw [e]
  exact axisBound h hab (by rw [e]; simp) (by rw [e]; simp) ij

/-- Every proper nonempty part of a circuit admits a crossing cell. -/
theorem crossing (h : noAxisCube L) (m : MinimalDependent L C) (aC : A ⊂ C)
    (ne : A.Nonempty) :
    ∃ a j, j ∈ C ∧ j ∉ A ∧ j ∈ supportPair L a ∧ (supportPair L a).card = 2 ∧
      supportPair L a ⊆ insert j A := by
  obtain ⟨⟨c,hc,z⟩,hm⟩ := m
  have ex : ∃ a, ∑ i ∈ A, c i * L i a ≠ 0 := by
    by_contra! hn
    obtain ⟨i,hi⟩ := ne
    exact hc i (aC.1 hi) (hm A aC c hn i hi)
  obtain ⟨a,ha⟩ := ex
  have hb : ∑ i ∈ C \ A, c i * L i a ≠ 0 := by rw [sum_sdiff_eq_sub aC.1,z,zero_sub];exact neg_ne_zero.mpr ha
  obtain ⟨i,hi,iv⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨j,hj,jv⟩ := exists_ne_zero_of_sum_ne_zero hb
  obtain ⟨jc,ja⟩ := mem_sdiff.mp hj
  have ij : i ≠ j := by rintro rfl;exact ja hi
  have ia : i ∈ supportPair L a := (hit L).mpr (right_ne_zero_of_mul iv)
  have jb : j ∈ supportPair L a := (hit L).mpr (right_ne_zero_of_mul jv)
  have E : supportPair L a = {i,j} := Subset.antisymm
    (axisBound h (Or.inl rfl) ia jb ij) (insert_subset ia (singleton_subset_iff.mpr jb))
  exact ⟨a,j,jc,ja,jb,card_eq_two.mpr ⟨i,j,ij,E⟩,by rw [E];exact insert_subset (mem_insert_of_mem hi) (singleton_subset_iff.mpr (mem_insert_self ..))⟩

theorem disjointAxes (h : noAxisCube L) {a b : Cell n}
    (ha : (supportPair L a).card = 2) (hb : (supportPair L b).card = 2)
    (diff : supportPair L a ≠ supportPair L b) : ¬sameAxis a b := by
  intro ax
  exact diff (eq_of_subset_of_card_le (coversAxis h ha ax) (by rw [ha,hb])).symm

omit [CharZero K] in
theorem zeroCell {a : Cell n} (hz : ∀ i, L i a = 0) : slotMap L (X a) = 0 := by
  funext S
  by_cases hs : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hs
    exact (slotMap_X L a i).trans (hz i)
  · exact slotMap_support L (cellOp K a) S hs


/-- At an off-diagonal intersection at most one slot remains. The circuit kills it. -/
theorem crossZero (h : noAxisCube L) (m : MinimalDependent L C) {a b : Cell n}
    (ha : (supportPair L a).card = 2) (hb : (supportPair L b).card = 2)
    (sa : supportPair L a ⊆ C) (diff : supportPair L a ≠ supportPair L b) :
    slotMap L (X (a.1,b.2)) = 0 := by
  let d : Cell n := (a.1,b.2)
  have da : supportPair L d ⊆ supportPair L a := coversAxis h ha (Or.inl rfl)
  have db : supportPair L d ⊆ supportPair L b := coversAxis h hb (Or.inr rfl)
  have dz : (supportPair L d).card ≤ 1 := by
    by_contra! hn
    exact diff ((eq_of_subset_of_card_le da (by omega)).symm.trans
      (eq_of_subset_of_card_le db (by omega)))
  obtain ⟨c,hc,z⟩ := m.1
  apply zeroCell
  intro i
  change L i d = 0
  by_contra hi
  have id' := (hit L).mpr hi
  have ic := sa (da id')
  have e := z d
  rw [sum_eq_single_of_mem i ic] at e
  · exact mul_ne_zero (hc i ic) hi e
  · intro j _ ji
    by_cases hj : L j d = 0
    · rw [hj,mul_zero]
    exact (ji (card_le_one.mp dz j ((hit L).mpr hj) i id')).elim

end PermExit1.F3
