module
public import PermPaper4Barriers.BandWindow
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Tactic.Ring

open Finset MvPolynomial
namespace PermPaper4Barriers.Band
@[expose] public section

abbrev Sign (n : ℕ) := Fin (n-1) → Bool

abbrev Short (n k : ℕ) := {t : Finset (Fin (n-1)) // t.card + 2 ≤ k}

theorem short_card (n k : ℕ) (hn : 1 ≤ n) : Fintype.card (Short n k) = loss n k := by
  unfold Short loss
  rw [Fintype.card_subtype]
  have hm : Set.MapsTo (card (α := Fin (n-1))) (↑(univ.filter (fun t : Finset (Fin (n-1)) => t.card + 2 ≤ k)))
      (↑(range n)) := by
    intro t _
    have ht := card_le_univ t
    rw [Fintype.card_fin] at ht
    exact mem_range.mpr (by omega)
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl ?_
  intro j _
  split_ifs with hj
  · have he : (univ.filter (fun t : Finset (Fin (n-1)) => t.card + 2 ≤ k)).filter
        (fun t => t.card = j) = powersetCard j univ := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      omega
    rw [he, card_powersetCard, card_univ, Fintype.card_fin]
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨h₁, h₂⟩ := mem_filter.mp ht
    exact hj (h₂ ▸ (mem_filter.mp h₁).2)

variable (K : Type) [Field K] {n : ℕ}

def bit (s : Sign n) (i : Fin (n-1)) : K := if s i then -1 else 1

def chi (t : Finset (Fin (n-1))) (s : Sign n) : K := ∏ i ∈ t, bit K s i

noncomputable def charPoly (t : Finset (Fin (n-1))) : MvPolynomial (Fin (n-1)) K :=
  ∏ i ∈ t, X i

theorem charPoly_degree (t : Finset (Fin (n-1))) :
    (charPoly K t).totalDegree ≤ t.card := by
  unfold charPoly
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_X]
    omega

theorem eval_charPoly (t : Finset (Fin (n-1))) (s : Sign n) :
    eval (bit K s) (charPoly K t) = chi K t s := by
  simp [charPoly, chi]

/-- The fixed-point-free involution negating just one sign. -/
def toggle (i : Fin (n-1)) (s : Sign n) : Sign n :=
  Function.update s i (!s i)

theorem bit_toggle (i : Fin (n-1)) (s : Sign n) :
    bit K (toggle i s) i = -bit K s i := by
  cases h : s i <;> simp [bit, toggle, h]

theorem bit_stable {i j : Fin (n-1)} (h : j ≠ i) (s : Sign n) :
    bit K (toggle i s) j = bit K s j := by
  simp [bit, toggle, h]

theorem chi_toggle {t : Finset (Fin (n-1))} {i : Fin (n-1)} (hi : i ∈ t) (s : Sign n) :
    chi K t (toggle i s) = -chi K t s := by
  unfold chi
  rw [← prod_erase_mul _ _ hi, ← prod_erase_mul t (bit K s) hi, bit_toggle, mul_neg]
  congr 2
  exact prod_congr rfl (fun _ hj => bit_stable K (mem_erase.mp hj).1 _)

theorem chi_stable {t : Finset (Fin (n-1))} {i : Fin (n-1)} (hi : i ∉ t) (s : Sign n) :
    chi K t (toggle i s) = chi K t s :=
  prod_congr rfl (fun _ hj => bit_stable K (ne_of_mem_of_not_mem hj hi) _)

theorem sign_cancel (i : Fin (n-1)) (f : Sign n → K)
    (h : ∀ s, f (toggle i s) = -f s) : ∑ s, f s = 0 := by
  refine sum_involution (fun s _ => toggle i s) (fun s _ => by simp [h])
    ?_ (fun _ _ => mem_univ _) ?_
  · intro s _ _ he
    have h' := congrFun he i
    cases hsi : s i <;> simp [toggle, hsi] at h'
  · intro s _
    funext j
    by_cases e : j = i <;> simp [toggle, e]

theorem chi_self (t : Finset (Fin (n-1))) (s : Sign n) : chi K t s * chi K t s = 1 := by
  unfold chi
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro j _
  cases h : s j <;> simp [bit, h]

theorem chi_orth (t u : Finset (Fin (n-1))) :
    ∑ s : Sign n, chi K t s * chi K u s = if t = u then (2:K)^(n-1) else 0 := by
  split_ifs with h
  · subst u
    simp [chi_self, Sign]
  · obtain ⟨i, hi⟩ := not_forall.mp (fun he => h (Finset.ext he))
    apply sign_cancel K i
    intro s
    by_cases ht : i ∈ t
    · have hu : i ∉ u := fun hu => hi (iff_of_true ht hu)
      rw [chi_toggle _ ht, chi_stable _ hu, neg_mul]
    · have hu : i ∈ u := Classical.byContradiction fun hnu => hi (iff_of_false ht hnu)
      rw [chi_stable _ ht, chi_toggle _ hu, mul_neg]

theorem low_zero {K : Type} [Field K] {n : ℕ} (p : MvPolynomial (Fin (n-1)) K)
    (hp : p.totalDegree + 2 ≤ n) :
    ∑ s : Sign n, chi K univ s * eval (bit K s) p = 0 := by
  rw [p.as_sum]
  simp only [map_sum, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro d hd
  have h₁ := le_totalDegree hd
  have h₂ : d.support.card ≤ d.sum (fun _ e => e) := by
    have ha : d.support.card = ∑ _ ∈ d.support, (1:ℕ) := by simp
    refine ha.le.trans (sum_le_sum ?_)
    intro i hi
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have hc : d.support.card < (univ : Finset (Fin (n-1))).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card hc
  apply sign_cancel K i
  intro s
  rw [chi_toggle K hi, neg_mul, eval_monomial, eval_monomial]
  congr 3
  apply Finsupp.prod_congr
  intro j hj
  rw [bit_stable _ (ne_of_mem_of_not_mem hj hi')]

end
end PermPaper4Barriers.Band

