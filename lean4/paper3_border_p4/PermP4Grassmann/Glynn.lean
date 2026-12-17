module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import PermP4Grassmann.Basic

@[expose] public section
noncomputable section
namespace PermP4Grassmann
namespace Glynn
open Finset

variable {n : ℕ} {a : Fin n}

/-- The distinguished coordinate has sign +1. -/
abbrev Signs (a : Fin n) := {i : Fin n // i ≠ a} → Bool

theorem card_signs (a : Fin n) : Fintype.card (Signs a) = 2 ^ (n - 1) := by
  simp [Signs]

def eps (R : Type*) [CommRing R] (s : Signs a) (i : Fin n) : R :=
  if h : i ≠ a then if s ⟨i,h⟩ then -1 else 1 else 1

/-- Flip coordinate k and renormalize if k is the distinguished coordinate. -/
def flip (k : Fin n) (s : Signs a) : Signs a :=
  fun i => if k = a ∨ i.val = k then !(s i) else s i

theorem flip_flip (k : Fin n) (s : Signs a) : flip k (flip k s) = s := by
  funext i
  by_cases h : k = a ∨ i.val = k <;> simp only [flip, h, ite_true, ite_false, Bool.not_not]

variable {R : Type*} [CommRing R]

theorem eps_sq (s : Signs a) (i : Fin n) : eps R s i * eps R s i = 1 := by
  unfold eps
  split_ifs <;> simp

theorem eps_flip (s : Signs a) (i k : Fin n) :
    eps R (flip k s) i = (if k = a then -1 else 1) * ((if i = k then -1 else 1) * eps R s i) := by
  by_cases hi : i = a
  · subst i
    by_cases hk : k = a
    · simp [eps, hk]
    · simp [eps, hk, Ne.symm hk]
  · by_cases hk : k = a
    · subst k
      cases hs : s ⟨i,hi⟩ <;> simp [eps, flip, hi, hs]
    · by_cases hik : i = k
      · subst i
        cases hs : s ⟨k,hk⟩ <;> simp [eps, flip, hk, hs]
      · simp [eps, flip, hi, hk, hik]

def weight (R : Type*) [CommRing R] (s : Signs a) := ∏ i, eps R s i

def coeff (R : Type*) [CommRing R] (s : Signs a) (w : Fin n → Fin n) :=
  weight R s * ∏ j, eps R s (w j)

theorem coeff_perm (s : Signs a) (σ : Equiv.Perm (Fin n)) : coeff R s σ = 1 := by
  rw [coeff, Equiv.prod_comp σ (eps R s), weight, ← prod_mul_distrib]
  simp [eps_sq]

theorem coeff_flip (s : Signs a) (w : Fin n → Fin n) (k : Fin n) (hk : ∀ i, w i ≠ k) :
    coeff R (flip k s) w = - coeff R s w := by
  unfold coeff weight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  have h (i : Fin n) : eps R (flip k s) i * eps R (flip k s) (w i) =
      (if i = k then -1 else 1) * (eps R s i * eps R s (w i)) := by
    rw [eps_flip, eps_flip]
    rw [ite_eq_right (hk i)]
    split_ifs <;> simp
  simp_rw [h]
  rw [prod_mul_distrib]
  simp

theorem cancel_missing (R : Type*) [CommRing R] (a : Fin n) (w : Fin n → Fin n)
    (hw : ¬ Function.Bijective w) : ∑ s : Signs a, coeff R s w = 0 := by
  have hn : ¬ Function.Surjective w :=
    fun h => hw ((Fintype.bijective_iff_surjective_and_card w).mpr ⟨h,rfl⟩)
  obtain ⟨k,hk⟩ := not_forall.mp hn
  have hm (i : Fin n) : w i ≠ k := fun he => hk ⟨i,he⟩
  refine sum_ninvolution (flip k) (fun s => by rw [coeff_flip s w k hm, add_neg_cancel]) ?_
    (fun _ => mem_univ _) (flip_flip k)
  intro s _ h
  obtain ⟨i,hi⟩ : ∃ i : {j : Fin n // j ≠ a}, k = a ∨ i.val = k := by
    by_cases ha : k = a
    · subst k
      exact ⟨⟨w a,hm a⟩,Or.inl rfl⟩
    · exact ⟨⟨k,ha⟩,Or.inr rfl⟩
  have hs := congrFun h i
  cases hsi : s i <;> simp [flip,hi,hsi] at hs

/-- A denominator-free signed expansion over any commutative ring.
Only bijective column choices survive the sign sum. -/
theorem signed_sum (a : Fin n) (z : Fin n → Fin n → R) :
    ∑ s : Signs a, weight R s * ∏ j, ∑ i, eps R s i * z i j =
      (2 : R) ^ (n-1) * ∑ σ : Equiv.Perm (Fin n), ∏ j, z (σ j) j := by
  classical
  have hexp (s : Signs a) :
      weight R s * ∏ j, ∑ i, eps R s i * z i j =
      ∑ w : Fin n → Fin n, coeff R s w * ∏ j, z (w j) j := by
    rw [Fintype.prod_sum, mul_sum]
    apply sum_congr rfl
    intro w _
    rw [prod_mul_distrib, ← mul_assoc, coeff]
  simp_rw [hexp]
  rw [sum_comm]
  simp_rw [← sum_mul]
  let B := univ.filter (fun w : Fin n → Fin n => Function.Bijective w)
  rw [← sum_subset (subset_univ B) ?_, mul_sum]
  · symm
    refine sum_bij (fun σ _ => (σ : Fin n → Fin n)) (fun σ _ =>
      mem_filter.mpr ⟨mem_univ _, σ.bijective⟩) ?_ ?_ ?_
    · intro σ _ τ _ h
      exact Equiv.ext (congrFun h)
    · intro w hw
      exact ⟨Equiv.ofBijective w (mem_filter.mp hw).2, mem_univ _, rfl⟩
    · intro σ _
      simp [coeff_perm]
  · intro w _ hw
    have h : ¬ Function.Bijective w := fun h => hw (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [cancel_missing R a w h, zero_mul]

open MvPolynomial

variable {K : Type*} [Field K]

theorem C_eps (s : Signs a) (i : Fin n) :
    C (eps K s i) = eps (Poly K n) s i := by
  unfold eps
  split_ifs <;> simp

theorem C_weight (s : Signs a) :
    C (weight K s) = weight (Poly K n) s := by
  simp only [weight, map_prod, C_eps]

/-- The normalized signed identity for arbitrary entries of a polynomial matrix. -/
theorem normalized [CharZero K] (a : Fin n) (z : Fin n → Fin n → Poly K n) :
    ∑ s : Signs a, C (((2 : K) ^ (n-1))⁻¹ * weight K s) * ∏ j, ∑ i, C (eps K s i) * z i j =
      ∑ σ : Equiv.Perm (Fin n), ∏ j, z (σ j) j := by
  simp only [map_mul, C_weight, C_eps, mul_assoc, ← mul_sum]
  rw [signed_sum a z, ← mul_assoc]
  have h : ((2 : K) ^ (n-1)) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [show (2 : Poly K n) ^ (n-1) = C ((2 : K) ^ (n-1)) by rw [map_pow,map_ofNat],
      ← map_mul, inv_mul_cancel₀ h, map_one, one_mul]

/-- Inverting permutations converts column indexing into the row indexing of the target. -/
theorem transpose (K : Type*) [Field K] (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), ∏ j, X (σ j, j)) = target K n := by
  unfold target
  refine Fintype.sum_equiv (Equiv.inv _) _ _ ?_
  intro σ
  simp only [Equiv.inv_apply]
  convert (Equiv.prod_comp σ (fun i => (X (i, σ.symm i) : Poly K n))) using 1
  simp

def col (K : Type*) [Field K] (s : Signs a) : Parent K n :=
  fun j g => if g.2 = j then eps K s g.1 else 0

theorem col_linear (s : Signs a) (j : Fin n) :
    linear (col K s j) = ∑ i, C (eps K s i) * X (i,j) := by
  simp [linear, col, Fintype.sum_prod_type, apply_ite C, ite_mul]

theorem glynn [CharZero K] (a : Fin n) :
    ∑ s : Signs a, C (((2 : K) ^ (n-1))⁻¹ * weight K s) * term (col K s) = target K n := by
  simp only [term, col_linear]
  exact (normalized a (fun i j => (X (i,j) : Poly K n))).trans (transpose K n)

end Glynn

open Glynn MvPolynomial Finset

variable {K : Type*} [Field K] {n m : ℕ}

theorem column_upper (K : Type*) [Field K] [CharZero K] (hn : 2 ≤ n) :
    ColumnOrdinary K n (2 ^ (n-1)) := by
  let a : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩
  let e := (Fintype.equivFinOfCardEq (card_signs a)).symm
  let T : Table K n (2 ^ (n-1)) :=
    ⟨fun i => ((2 : K) ^ (n-1))⁻¹ * weight K (e i), fun i => col K (e i)⟩
  refine ⟨_, le_rfl, T, ?_, ?_⟩
  · intro _ i j g h
    simp [T, col, h]
  · exact (Equiv.sum_comp e (fun s => C (((2 : K) ^ (n-1))⁻¹ * weight K s) *
      term (col K s))).trans (glynn a)

namespace Glynn

/-- Coefficients of the signed sum of the physical linear forms. -/
def signedLinear {a : Fin n} (p : Parent K n) (s : Signs a) : Cell n → K :=
  fun g => ∑ i, eps K s i * p i g

theorem linear_signed {a : Fin n} (p : Parent K n) (s : Signs a) :
    linear (signedLinear p s) = ∑ i, C (eps K s i) * linear (p i) := by
  simp only [linear, signedLinear, map_sum, map_mul, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

def powerWeight (K : Type*) [Field K] {a : Fin n} (s : Signs a) : K :=
  (n.factorial : K)⁻¹ * (((2 : K) ^ (n-1))⁻¹ * weight K s)

/-- The signed polarization identity, with exactly 2^(n-1) weighted powers. -/
theorem polarization [CharZero K] (a : Fin n) (p : Parent K n) :
    ∑ s : Signs a, C (powerWeight K s) * (linear (signedLinear p s)) ^ n = term p := by
  have h := normalized a (fun i _ => linear (p i))
  have hperm (σ : Equiv.Perm (Fin n)) :
      ∏ j, linear (p (σ j)) = term p := Equiv.prod_comp σ (fun i => linear (p i))
  simp only [hperm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, prod_const] at h
  unfold powerWeight
  simp only [map_mul, linear_signed, mul_assoc, ← mul_sum] at h ⊢
  rw [h, ← mul_assoc]
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [show (n.factorial : Poly K n) = C (n.factorial : K) by rw [map_natCast],
    ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]

end Glynn

/-- The affine cone over the secant of the Veronese, before taking closure.
Weights are explicit so the notion works over arbitrary characteristic-zero fields. -/
def waringLocus (K : Type*) [Field K] (n m : ℕ) : Set (Poly K n) :=
  {x | ∃ r ≤ m, ∃ w : Fin r → K, ∃ v : Fin r → Cell n → K,
    ∑ i, C (w i) * (linear (v i)) ^ n = x}

def WaringBorder (K : Type*) [Field K] (n m : ℕ) :=
  target K n ∈ zcl K (waringLocus K n m)

theorem waring_of_chow [CharZero K] (hn : 2 ≤ n) :
    exactLocus K n m false ⊆ waringLocus K n (m * 2 ^ (n-1)) := by
  rintro _ ⟨r,hr,T,_,rfl⟩
  let a : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩
  let e : Fin (r * 2 ^ (n-1)) ≃ Fin r × Signs a :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, card_signs])).symm
  let w : Fin r × Signs a → K := fun i => T.w i.1 * powerWeight K i.2
  let v : Fin r × Signs a → Cell n → K := fun i => signedLinear (T.L i.1) i.2
  refine ⟨_, Nat.mul_le_mul_right _ hr, w ∘ e, v ∘ e, ?_⟩
  refine (Equiv.sum_comp e (fun i => C (w i) * (linear (v i)) ^ n)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [w, v, map_mul, mul_assoc, ← mul_sum, polarization, tableValue]

theorem waring_chow_ineq [CharZero K] (hn : 2 ≤ n) (h : Border K n m) :
    WaringBorder K n (m * 2 ^ (n-1)) :=
  closure_mono (waring_of_chow hn) h

end PermP4Grassmann
