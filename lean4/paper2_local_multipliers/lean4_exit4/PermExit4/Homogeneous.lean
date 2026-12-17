module
public import PermExit4.ExactDegree
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K σ : Type*} [Field K] [Fintype σ] {n m : ℕ}
open MvPolynomial

theorem factor_monomial {s : σ →₀ ℕ} (h : s.degree = n) :
    ∃ y : Slots K σ n, ordinary y = monomial s (1 : K) := by
  classical
  induction n generalizing s with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff _).mp h]
    exact ⟨0,by simp [ordinary]⟩
  | succ n ih =>
    have hn : s ≠ 0 := by intro e; simp [e] at h
    obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hn
    have hl : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
    let t := s - Finsupp.single i 1
    have he : Finsupp.single i 1 + t = s := add_tsub_cancel_of_le hl
    have ht : t.degree = n := by
      rw [← he,map_add,Finsupp.degree_single] at h
      omega
    obtain ⟨y,hy⟩ := ih ht
    refine ⟨Fin.cons (α := fun _ => σ → K) (Pi.single i 1) y,?_⟩
    rw [ordinary,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    change _ * ordinary y = _
    rw [hy]
    have e : form (Pi.single i (1 : K)) = monomial (Finsupp.single i 1) (1 : K) := by
      simp [form,Pi.single_apply,ite_smul,X]
    rw [e,monomial_mul_monomial,he,one_mul]

theorem homogeneous_generated {P : MvPolynomial σ K} (hn : 0 < n) (h : P.IsHomogeneous n) :
    P ∈ AddSubmonoid.closure (products (linearForms K σ) n) := by
  rw [P.as_sum]
  refine AddSubmonoid.sum_mem _ fun s hs => AddSubmonoid.subset_closure ?_
  obtain ⟨y,hy⟩ := factor_monomial (K := K) (s := s) (n := n)
    (by rw [Finsupp.degree_apply,h.degree_eq_sum_deg_support hs])
  rw [← image_products]
  let i : Fin n := ⟨0,hn⟩
  let c := P.coeff s
  refine ⟨Function.update y i (c • y i),?_⟩
  have he : ordinary (Function.update y i (c • y i)) = c • ordinary y := by
    rw [ordinary,ordinary,← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase univ (fun j => form (y j)) (mem_univ i), Function.update_self,
      map_smul,smul_mul_assoc]
    congr 2
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he,hy,smul_monomial,smul_eq_mul,mul_one]

theorem pure_homogeneous [CharZero K] {Y : Type*} {R : Subalgebra K (Y → K)}
    [NoZeroDivisors R] {φ : Y → MvPolynomial σ K} {U : Set (Fin m → Y)}
    (hn : 0 < n) (hφ : Regular R φ) (hi : products (linearForms K σ) n ⊆ Set.range φ)
    (hu : Patch R U) {f : MvPolynomial σ K → K} (hf : f ∈ polynomials K _ (2*m))
    (he : ∀ y ∈ U, f (∑ i, φ (y i)) = 0) :
    ∀ P : MvPolynomial σ K, P.IsHomogeneous n → f P = 0 :=
  fun _ h => pure_chow hn hφ hi hu hf he (homogeneous_generated hn h)

end PermExit4

