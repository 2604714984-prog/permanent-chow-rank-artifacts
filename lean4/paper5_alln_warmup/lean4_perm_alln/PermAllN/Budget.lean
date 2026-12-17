module

public import PermAllN.Square
public import Mathlib.Algebra.Order.Floor.Div

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

section Rank

variable {K X Y V W : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

abbrev rk (f : X →ₗ[K] V) := finrank K (LinearMap.range f)

theorem restrict_rank [FiniteDimensional K X] (f : X →ₗ[K] V) (S : Submodule K X) :
    rk (f.domRestrict S) + finrank K ↥(S ⊓ ker f) = finrank K S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [ker_domRestrict, ← S.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

theorem quotient_rank [FiniteDimensional K X] (s : X →ₗ[K] W) (p : X →ₗ[K] Y)
    (h : ker s ≤ ker p) :
    rk (s.domRestrict (ker p)) + rk p = rk s := by
  have a := restrict_rank s (ker p)
  rw [inf_eq_right.mpr h] at a
  have b := s.finrank_range_add_finrank_ker
  have c := p.finrank_range_add_finrank_ker
  unfold rk at *
  omega

/-- The degree k part of the kernel comparison for the joint image.
Taking the sum along one parity cancels the two actual-image dimensions. -/
theorem rank_step [FiniteDimensional K X] [FiniteDimensional K V]
    (U : Submodule K V) (M : V →ₗ[K] W) (s : X →ₗ[K] W) (p : X →ₗ[K] Y)
    (h : ker s ≤ ker p)
    (hM : ∀ v ∈ U, ∃ x, p x = 0 ∧ s x = M v) :
    finrank K U + rk p ≤ rk s + finrank K (ker M) := by
  have hi : LinearMap.range (M.domRestrict U) ≤ LinearMap.range (s.domRestrict (ker p)) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨x, hx, he⟩ := hM v v.property
    exact ⟨⟨x,hx⟩, he⟩
  have h₁ := Submodule.finrank_mono hi
  have h₂ := Submodule.finrank_mono (inf_le_right : U ⊓ ker M ≤ ker M)
  have h₃ := restrict_rank M U
  have h₄ := quotient_rank s p h
  unfold rk at *
  omega

end Rank

/-- The extension by zero of binomial coefficients lets both parities
use the same endpoint strictly beyond n. -/
def total (n e i : ℕ) := ∑ j ∈ Finset.range (i+1), (n.choose (e+2*j))^2
def peak (n e : ℕ) := (Finset.range (n+2)).sup fun j => n.choose (e+2*j)
def bound (n e : ℕ) := total n e (n+1) ⌈/⌉ peak n e
def Dn (n : ℕ) := max (bound n 0) (bound n 1)

theorem le_peak (n e i : ℕ) : n.choose (e+2*i) ≤ peak n e := by
  by_cases hi : i < n+2
  · exact Finset.le_sup (f := fun j => n.choose (e+2*j)) (mem_range.mpr hi)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- Before the middle the deficit is zero. After crossing the middle
the unused capacity is exactly the current layer width. -/
theorem telescope (n m e : ℕ) (w : ℕ → ℕ)
    (base : n.choose e ^ 2 ≤ w e)
    (step : ∀ k, (2*k+2 ≤ n → w k + n.choose (k+2) ^ 2 ≤ w (k+2)) ∧
      (n < 2*k+2 → w k + n.choose (k+2) ^ 2 + m * n.choose (k+2) ≤ w (k+2) + m * n.choose k))
    (cap : ∀ k, w k ≤ m * n.choose k) (he : e ≤ n) :
    bound n e ≤ m := by
  have hp : 0 < peak n e := (Nat.choose_pos he).trans_le (by simpa using le_peak n e 0)
  apply (ceilDiv_le_iff_le_mul hp).mpr
  rw [mul_comm]
  have aux (i : ℕ) :
      (2*(e+2*i) ≤ n → total n e i ≤ w (e+2*i)) ∧
      total n e i + m * n.choose (e+2*i) ≤ w (e+2*i) + m * peak n e := by
    induction i with
    | zero =>
      simp only [total, Nat.mul_zero, Nat.add_zero]
      exact ⟨fun _ => base, Nat.add_le_add base (Nat.mul_le_mul_left m (by
        simpa using le_peak n e 0))⟩
    | succ i ih =>
      have ht : total n e (i+1) = total n e i + n.choose (e+2*(i+1)) ^ 2 :=
        sum_range_succ _ _
      rw [ht]
      have hs := step (e+2*i)
      have hb := Nat.mul_le_mul_left m (le_peak n e (i+1))
      rw [show e+2*(i+1) = e+2*i+2 by omega] at hb ⊢
      by_cases h : 2*(e+2*i)+2 ≤ n
      · have ha := ih.1 (by omega)
        have := hs.1 h
        omega
      · have := hs.2 (by omega)
        omega
  have h := (aux (n+1)).2
  have hc := cap (e+2*(n+1))
  omega

end PermAllN
