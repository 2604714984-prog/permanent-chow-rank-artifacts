module
public import PermAllN.Budget

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

variable {K α : Type*} [Field K]

abbrev Endo (K α : Type*) [Field K] := Module.End K (α → K)

/-- Weight measured upward from the centre. -/
structure Ladder (U D : Endo K α) (h : α → ℤ) : Prop where
  comm : ∀ (x : α → K) t, U (D x) t = D (U x) t + (h t : K) * x t
  shift : ∀ (x : α → K) t, U (fun s => (h s : K) * x s) t = ((h t : K)-2) * U x t

namespace Ladder
variable {U D : Endo K α} {h : α → ℤ} (L : Ladder U D h)
include L

theorem power (j : ℕ) (x : α → K) (t : α) :
    (U^(j+1)) (D x) t = D ((U^(j+1)) x) t +
      ((j:K)+1) * ((h t:K)-j) * (U^j) x t := by
  induction j generalizing t with
  | zero => simpa using L.comm x t
  | succ j ih =>
    have e : (U^(j+1)) (D x) = D ((U^(j+1)) x) +
        ((j:K)+1) • ((fun s => (h s:K) * (U^j) x s) - (j:K) • (U^j) x) := by
      funext s
      rw [ih]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [pow_succ' U (j+1), mul_apply_eq_comp, e, map_add, map_smul, map_sub,
      map_smul, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, L.shift, L.comm, mul_apply_eq_comp, pow_succ' U j, mul_apply_eq_comp]
    push_cast
    ring

/-- In a finite string, a highest vector of weight h cannot come
from more than h raising steps. No splitting field is required. -/
theorem height [CharZero K] (P : (α → K) → Prop)
    (stable : ∀ x, P x → P (D x)) (b : ℕ)
    (nil : ∀ x, P x → ∀ j : ℕ, b < j → (U^j) x = 0)
    (j : ℕ) (x : α → K) (hx : P x) (hz : (U^(j+1)) x = 0) (t : α)
    (ht : (U^j) x t ≠ 0) : (j : ℤ) ≤ h t := by
  by_contra! bad
  have grow (i : ℕ) (hi : j ≤ i) :
      ∃ y, P y ∧ (U^(i+1)) y = 0 ∧ (U^i) y t ≠ 0 := by
    induction i, hi using Nat.le_induction with
    | base => exact ⟨x,hx,hz,ht⟩
    | succ i hi ih =>
      obtain ⟨y,hy,he,hn⟩ := ih
      refine ⟨D y,stable y hy,?_,?_⟩
      · have he' : (U^(i+1+1)) y = 0 := by
          rw [pow_succ', mul_apply_eq_comp, he, map_zero]
        funext s
        rw [L.power, he', he, map_zero]
        simp
      · rw [L.power, he, map_zero, Pi.zero_apply, zero_add]
        have hnz : (h t : K) ≠ (i : K) := by exact_mod_cast (show h t ≠ (i : ℤ) by omega)
        exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero i)
          (sub_ne_zero.mpr hnz)) hn
  obtain ⟨y,hy,_,hn⟩ := grow (b+j+1) (by omega)
  exact hn (by rw [nil y hy _ (by omega)]; rfl)

end Ladder
end PermAllN
