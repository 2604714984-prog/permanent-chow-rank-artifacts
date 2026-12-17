module

public import PermPaper4Barriers.GradModel
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Nat.Choose.Multinomial

open Finset MvPolynomial
namespace PermPaper4Barriers.Band
@[expose] public section
noncomputable section
variable {K : Type} [Field K] {n k l : ℕ}

def sqIdx (t : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ i ∈ t, Finsupp.single i 1

theorem sq_apply (t : Finset (Fin n)) (i : Fin n) :
    sqIdx t i = if i ∈ t then 1 else 0 := by
  simp [sqIdx, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem sq_support (t : Finset (Fin n)) : (sqIdx t).support = t := by
  ext i
  simp [Finsupp.mem_support_iff, sq_apply]

theorem sq_sum (t : Finset (Fin n)) : (sqIdx t).sum (fun _ m => m) = t.card := by
  unfold Finsupp.sum
  rw [sq_support]
  simp [sq_apply]

theorem sq_degree (t : Finset (Fin n)) : (sqIdx t).degree = t.card := by
  exact sq_sum t

theorem sq_multinomial (t : Finset (Fin n)) : (sqIdx t).multinomial = t.card.factorial := by
  unfold Finsupp.multinomial
  have h : (sqIdx t).sum (fun _ => id) = t.card := sq_sum t
  rw [h]
  unfold Finsupp.prod
  rw [sq_support]
  rw [prod_eq_one (fun i hi => by simp [sq_apply, hi]), Nat.div_one]

theorem sq_prod {R : Type*} [CommMonoid R] (t : Finset (Fin n)) (a : Fin n → R) :
    (sqIdx t).prod (fun i m => a i ^ m) = ∏ i ∈ t, a i := by
  unfold Finsupp.prod
  rw [sq_support]
  exact prod_congr rfl (fun i hi => by simp [sq_apply, hi])

theorem sq_coeff_mul (t : Finset (Fin n)) (P Q : MvPolynomial (Fin n) K) :
    (P*Q).coeff (sqIdx t) =
      ∑ u ∈ t.powerset, P.coeff (sqIdx u) * Q.coeff (sqIdx (t \ u)) := by
  rw [coeff_mul]
  symm
  refine sum_bij (fun u _ => (sqIdx u, sqIdx (t \ u))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    rw [mem_antidiagonal]
    ext i
    have hi : i ∈ u → i ∈ t := fun hi => mem_powerset.mp hu hi
    simp only [Finsupp.add_apply, sq_apply, mem_sdiff]
    split_ifs <;> tauto
  · intro u _ v _ h
    simpa only [sq_support] using congrArg (fun e => e.1.support) h
  · rintro ⟨x,y⟩ h
    have he (i : Fin n) : x i + y i = if i ∈ t then 1 else 0 := by
      rw [← sq_apply]
      exact congrArg (fun a : Fin n →₀ ℕ => a i) (mem_antidiagonal.mp h)
    refine ⟨x.support, mem_powerset.mpr ?_, ?_⟩
    · intro i hi
      have := he i
      rw [Finsupp.mem_support_iff] at hi
      split_ifs at this <;> omega
    · apply Prod.ext
      · ext i
        have := he i
        simp only [sq_apply, Finsupp.mem_support_iff]
        split_ifs at * <;> omega
      · ext i
        have := he i
        by_cases h₁ : i ∈ t <;> by_cases h₂ : x i = 0 <;>
          simp [sq_apply, h₁, h₂] at this ⊢ <;> omega

theorem sq_coeff_hom (t : Finset (Fin n)) (P Q : MvPolynomial (Fin n) K)
    (hp : P.IsHomogeneous k) :
    (P*Q).coeff (sqIdx t) =
      ∑ u : {u : Finset (Fin n) // u.card = k},
        P.coeff (sqIdx u.val) * (if u.val ⊆ t then Q.coeff (sqIdx (t \ u.val)) else 0) := by
  let f := fun u : Finset (Fin n) =>
    P.coeff (sqIdx u) * (if u ⊆ t then Q.coeff (sqIdx (t \ u)) else 0)
  rw [sq_coeff_mul, ← sum_subtype (p := fun u : Finset (Fin n) => u.card = k)
    (univ.filter (fun u => u.card = k)) (by simp) f]
  rw [sum_filter]
  refine Eq.trans ?_ (sum_subset (subset_univ t.powerset) ?_)
  · refine sum_congr rfl ?_
    intro u hu
    have he := mem_powerset.mp hu
    by_cases h : u.card = k
    · simp [f, h, he]
    · simp [h, hp.coeff_eq_zero (show (sqIdx u).degree ≠ k by rwa [sq_degree])]
  · intro u _ hu
    simp only [mem_powerset] at hu
    simp [f, hu]

theorem sq_coeff_triple (P Q H : MvPolynomial (Fin n) K)
    (hp : P.IsHomogeneous k) (hq : Q.IsHomogeneous l) :
    (P * Q * H).coeff (sqIdx univ) =
      ∑ t : {t : Finset (Fin n) // t.card = k},
        ∑ u : {u : Finset (Fin n) // u.card = l},
          P.coeff (sqIdx t.val) * Q.coeff (sqIdx u.val) *
            (if Disjoint t.val u.val then H.coeff (sqIdx (univ \ (t.val ∪ u.val))) else 0) := by
  rw [mul_assoc, sq_coeff_hom _ _ _ hp]
  refine sum_congr rfl ?_
  intro t _
  rw [ite_eq_left (subset_univ _), sq_coeff_hom _ _ _ hq, mul_sum]
  refine sum_congr rfl ?_
  intro u _
  have hd : u.val ⊆ univ \ t.val ↔ Disjoint t.val u.val := by
    rw [← compl_eq_univ_sdiff, subset_compl_iff_disjoint_right, disjoint_comm]
  have he : (univ \ t.val) \ u.val = univ \ (t.val ∪ u.val) := by
    ext i
    simp
  simp only [← mul_assoc, he, hd]

end
end
end PermPaper4Barriers.Band

