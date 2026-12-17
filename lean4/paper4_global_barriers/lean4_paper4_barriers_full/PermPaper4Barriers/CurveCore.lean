module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PermPaper4Barriers.Curve

open scoped BigOperators Classical
open Polynomial MvPolynomial

/- Selected arithmetic, column words and border identities adapted from the frozen
   PermNonClosed.FlatLimitSeparation core. The actual nonconstant block
   determinants and independence are proved in CurveB. -/
/-- Half-degree lower central layer `r = ⌊n / 2⌋`. -/
def halfR (n : ℕ) : ℕ := n / 2

/-- Half-degree upper central layer `h = n - ⌊n / 2⌋`. -/
def halfH (n : ℕ) : ℕ := n - n / 2

/-- Glynn count `G_n = 2^(n - 1)`. -/
def glynnG (n : ℕ) : ℕ := 2 ^ (n - 1)

/-- Central binomial coefficient `d_n = C(n, ⌊n / 2⌋)`. -/
def centralD (n : ℕ) : ℕ := Nat.choose n (n / 2)

/-- Basic identity `r + h = n`. -/
theorem halfR_add_halfH (n : ℕ) : halfR n + halfH n = n := by
  unfold halfR halfH
  omega

/-- Central binomial symmetry `C(n, h) = C(n, r) = d_n`. -/
theorem choose_halfH_eq_centralD (n : ℕ) : Nat.choose n (halfH n) = centralD n := by
  unfold halfH centralD
  exact Nat.choose_symm (Nat.div_le_self n 2)

/-- Strict inequality `C(2m, m - 1) < C(2m, m)` for all `m ≥ 1`. -/
theorem choose_two_mul_pred_lt (m : ℕ) (hm : 1 ≤ m) :
    Nat.choose (2 * m) (m - 1) < Nat.choose (2 * m) m := by
  have h1 : Nat.choose (2 * m) m * m = Nat.choose (2 * m) (m - 1) * (m + 1) := by
    have h := Nat.choose_succ_right_eq (2 * m) (m - 1)
    have hsub : 2 * m - (m - 1) = m + 1 := by omega
    have hsucc : m - 1 + 1 = m := by omega
    rw [hsucc, hsub] at h
    exact h
  have hpos : 0 < Nat.choose (2 * m) (m - 1) :=
    Nat.choose_pos (by omega)
  nlinarith

/-- Central binomial coefficient is strictly less than `2^(n - 1)` for all `n ≥ 3`. -/
theorem centralD_lt_glynnG {n : ℕ} (hn : 3 ≤ n) : centralD n < glynnG n := by
  unfold centralD glynnG
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 2 ≤ m := by omega
      have hdiv1 : (m + m) / 2 = m := by omega
      have hdiv2 : (m + m + 1) / 2 = m := by omega
      rw [hdiv1] at ih
      rw [hdiv2]
      have hpas : Nat.choose (m + m + 1) m =
          Nat.choose (m + m) (m - 1) + Nat.choose (m + m) m := by
        have h := Nat.choose_succ_succ (m + m) (m - 1)
        have hm1 : (m - 1).succ = m := by omega
        rw [hm1] at h
        exact h
      have hlt : Nat.choose (m + m) (m - 1) < Nat.choose (m + m) m := by
        have := choose_two_mul_pred_lt m (by omega)
        simpa [two_mul] using this
      have hpow : 2 ^ (m + m + 1 - 1) = 2 * 2 ^ (m + m - 1) := by
        have heq : m + m + 1 - 1 = (m + m - 1) + 1 := by omega
        rw [heq, pow_succ']
      omega
    · have hm : 1 ≤ m := by omega
      have hdiv1 : (2 * m + 1) / 2 = m := by omega
      have hdiv2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [hdiv1] at ih
      rw [hdiv2]
      have hpas : Nat.choose (2 * m + 1 + 1) (m + 1) =
          Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) :=
        Nat.choose_succ_succ (2 * m + 1) m
      have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        have h := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
        have hsub : 2 * m + 1 - m = m + 1 := by omega
        rw [hsub] at h
        exact h
      have hpow : 2 ^ (2 * m + 1 + 1 - 1) = 2 * 2 ^ (2 * m + 1 - 1) := by
        have heq : 2 * m + 1 + 1 - 1 = (2 * m + 1 - 1) + 1 := by omega
        rw [heq, pow_succ']
      omega

/-- Exact central flat slack `D_* = d(d - G_n)` in `ℤ`. -/
def centralFlatSlack (n : ℕ) : ℤ :=
  (centralD n : ℤ) * ((centralD n : ℤ) - (glynnG n : ℤ))

/-- For every `n ≥ 4` (in fact `n ≥ 3`), the Curve B central flat slack is strictly negative. -/
theorem centralFlatSlack_neg {n : ℕ} (hn : 4 ≤ n) : centralFlatSlack n < 0 := by
  unfold centralFlatSlack
  have hd : (0 : ℤ) < (centralD n : ℤ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have hlt : (centralD n : ℤ) < (glynnG n : ℤ) := by
    exact_mod_cast centralD_lt_glynnG (by omega)
  nlinarith

/-- Tightened Vandermonde condition: `n ^ ⌊n / 2⌋ ≥ 2 ^ (n - 1)` holds for ALL `n ≥ 4`
(strengthening the manuscript's `n ≥ 5` remark in §4.2). -/
theorem vandermonde_capacity_all_ge4 {n : ℕ} (hn : 4 ≤ n) :
    glynnG n ≤ n ^ (halfR n) := by
  suffices hmain : ∀ k : ℕ, 4 ≤ k → glynnG k ≤ k ^ (halfR k) from hmain n hn
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    unfold glynnG halfR
    by_cases hk4 : k = 4
    · subst hk4; decide
    · by_cases hk5 : k = 5
      · subst hk5; decide
      · have hk6 : 6 ≤ k := by omega
        have hprev : 2 ^ (k - 2 - 1) ≤ (k - 2) ^ ((k - 2) / 2) :=
          ih (k - 2) (by omega) (by omega)
        have hdiv : k / 2 = (k - 2) / 2 + 1 := by omega
        have hpowG : 2 ^ (k - 1) = 4 * 2 ^ (k - 2 - 1) := by
          have heq : k - 1 = (k - 2 - 1) + 2 := by omega
          rw [heq, pow_add]; ring
        rw [hpowG, hdiv, pow_succ]
        have hmono : (k - 2) ^ ((k - 2) / 2) ≤ k ^ ((k - 2) / 2) :=
          Nat.pow_le_pow_left (by omega) _
        have hmul : 4 * 2 ^ (k - 2 - 1) ≤ k * k ^ ((k - 2) / 2) := by
          calc 4 * 2 ^ (k - 2 - 1)
              ≤ 4 * (k - 2) ^ ((k - 2) / 2) := Nat.mul_le_mul_left 4 hprev
            _ ≤ 4 * k ^ ((k - 2) / 2) := Nat.mul_le_mul_left 4 hmono
            _ ≤ k * k ^ ((k - 2) / 2) := Nat.mul_le_mul_right _ (by omega)
        simpa [mul_comm] using hmul

/-- At `n = 3`, the Vandermonde capacity inequality fails (`4 > 3^1`), showing `n = 4` is exact. -/
theorem vandermonde_capacity_fails_at_3 : ¬ (glynnG 3 ≤ 3 ^ (halfR 3)) := by decide

/-- Integer bitmask of a subset `S : Finset (Fin k)`: `∑_{i ∈ S} 2^(i.val)`. -/
def subsetMask {k : ℕ} (S : Finset (Fin k)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

/-- Monotonicity of bitmasks: `S ⊆ T → subsetMask S ≤ subsetMask T`. -/
theorem subsetMask_mono {k : ℕ} {S T : Finset (Fin k)} (h : S ⊆ T) :
    subsetMask S ≤ subsetMask T :=
  Finset.sum_le_sum_of_subset h

/-- The sum of all `2^i` for `i : Fin k` equals `2^k - 1`. -/
theorem subsetMask_univ_add_one (k : ℕ) :
    subsetMask (Finset.univ : Finset (Fin k)) + 1 = 2 ^ k := by
  unfold subsetMask
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    omega

/-- The integer mask of any subset of `Fin k` is strictly less than `2^k`. -/
theorem subsetMask_lt_pow {k : ℕ} (S : Finset (Fin k)) : subsetMask S < 2 ^ k := by
  have hle : subsetMask S ≤ subsetMask (Finset.univ : Finset (Fin k)) :=
    subsetMask_mono (Finset.subset_univ S)
  have hsum := subsetMask_univ_add_one k
  omega

/-- Subset bitmask is injective on `Finset (Fin k)`. -/
theorem subsetMask_injective {k : ℕ} : Function.Injective (@subsetMask k) := by
  induction k with
  | zero =>
    intro S T _
    exact Subsingleton.elim S T
  | succ m ih =>
    intro S T hEq
    let split : Finset (Fin (m + 1)) → Finset (Fin m) :=
      fun A => Finset.univ.filter (fun i : Fin m => i.castSucc ∈ A)
    have hsplit : ∀ A : Finset (Fin (m + 1)),
        subsetMask A = subsetMask (split A) + if Fin.last m ∈ A then 2 ^ m else 0 := by
      intro A
      unfold subsetMask
      have h1 : A = (split A).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ ∪
          (if Fin.last m ∈ A then {Fin.last m} else ∅) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, split,
          Finset.mem_filter, Finset.mem_univ, true_and]
        refine Fin.lastCases ?_ ?_ x
        · constructor
          · intro hx; right; simp [hx]
          · rintro (⟨a, _, ha⟩ | hx)
            · exact absurd ha (Fin.castSucc_ne_last a)
            · by_cases hmem : Fin.last m ∈ A
              · exact hmem
              · simp [hmem] at hx
        · intro i
          constructor
          · intro hx; left; exact ⟨i, hx, rfl⟩
          · rintro (⟨a, ha, hEq2⟩ | hx)
            · rw [Fin.castSucc_inj.mp hEq2] at ha; exact ha
            · split_ifs at hx with hmem
              · exact absurd (Finset.mem_singleton.mp hx) (Fin.castSucc_ne_last i)
              · exact absurd hx (Finset.notMem_empty _)
      have hdisj : Disjoint
          ((split A).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩)
          (if Fin.last m ∈ A then {Fin.last m} else ∅) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
        split_ifs at hx2 with hmem
        · exact Fin.castSucc_ne_last a (Finset.mem_singleton.mp hx2)
        · exact Finset.notMem_empty _ hx2
      conv_lhs => rw [h1]
      rw [Finset.sum_union hdisj, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Fin.val_castSucc]
      split_ifs <;> simp
    have hS := hsplit S
    have hT := hsplit T
    have hltS := subsetMask_lt_pow (split S)
    have hltT := subsetMask_lt_pow (split T)
    have hlast : (Fin.last m ∈ S) ↔ (Fin.last m ∈ T) := by
      by_cases h1 : Fin.last m ∈ S <;> by_cases h2 : Fin.last m ∈ T
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte, add_zero] at hS hT; omega
      · simp only [h1, h2, ↓reduceIte, add_zero] at hS hT; omega
      · simp [h1, h2]
    have hsubEq : subsetMask (split S) = subsetMask (split T) := by
      by_cases h1 : Fin.last m ∈ S
      · have h2 : Fin.last m ∈ T := hlast.mp h1
        simp only [h1, h2, ↓reduceIte] at hS hT; omega
      · have h2 : Fin.last m ∉ T := fun h => h1 (hlast.mpr h)
        simp only [h1, h2, ↓reduceIte, add_zero] at hS hT; omega
    have hsplitEq : split S = split T := ih hsubEq
    ext x
    refine Fin.lastCases ?_ ?_ x
    · exact hlast
    · intro i
      have := Finset.ext_iff.mp hsplitEq i
      simpa [split] using this

/-! ## Section 1.4: Curve A — Pole-Bearing All-Order `2^(n-1)` Collision Family (Eq. (8)) -/

/-- Exact permanent polynomial `perm_n` in `R[X_{r,c}]`. -/
noncomputable def permPoly (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) R :=
  ∑ π : Equiv.Perm (Fin n), ∏ c : Fin n, MvPolynomial.X (π c, c)

/-- Column-word degree vector in `(Fin n × Fin n) →₀ ℕ` for `r : Fin n → Fin n`. -/
noncomputable def colWordDeg {n : ℕ} (r : Fin n → Fin n) : (Fin n × Fin n) →₀ ℕ :=
  ∑ c : Fin n, Finsupp.single (r c, c) 1

/-- Evaluation of a finite sum of `Finsupp`s at a point. -/
theorem finsupp_sum_apply_pt {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]

/-- Evaluation of `colWordDeg r` at `(i, c)` is `1` iff `r c = i`, else `0`. -/
theorem colWordDeg_apply {n : ℕ} (r : Fin n → Fin n) (i c : Fin n) :
    colWordDeg r (i, c) = if r c = i then 1 else 0 := by
  unfold colWordDeg
  rw [finsupp_sum_apply_pt, Finset.sum_eq_single c]
  · simp [Finsupp.single_apply, eq_comm]
  · intro c' _ hc'
    have hpair : ¬ (r c', c') = (i, c) := fun h => hc' (Prod.mk.inj h).2
    simp [hpair]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- `colWordDeg` is injective: distinct column words give distinct monomials. -/
theorem colWordDeg_injective {n : ℕ} : Function.Injective (@colWordDeg n) := by
  intro r₁ r₂ hEq
  funext c
  have h1 := congrArg (fun d => d (r₁ c, c)) hEq
  rw [colWordDeg_apply, colWordDeg_apply] at h1
  simp only [↓reduceIte] at h1
  by_cases h2 : r₂ c = r₁ c
  · exact h2.symm
  · simp only [h2, ↓reduceIte] at h1
    exact absurd h1 one_ne_zero

/-- Monomial product `∏ c, X (r c, c)` equals `MvPolynomial.monomial (colWordDeg r) 1`. -/
theorem prod_X_eq_monomial_colWordDeg {R : Type*} [CommSemiring R] {n : ℕ} (r : Fin n → Fin n) :
    (∏ c : Fin n, (MvPolynomial.X (r c, c) : MvPolynomial (Fin n × Fin n) R)) =
      MvPolynomial.monomial (colWordDeg r) 1 := by
  unfold colWordDeg
  have h : ∀ s : Finset (Fin n),
      (∏ c ∈ s, (MvPolynomial.X (r c, c) : MvPolynomial (Fin n × Fin n) R)) =
        MvPolynomial.monomial (∑ c ∈ s, Finsupp.single (r c, c) 1) 1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [MvPolynomial.monomial_zero']
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  exact h Finset.univ

/-- Coefficient of any column-word monomial in `permPoly R n`: `1` if `r` is bijective, else `0`. -/
theorem permPoly_coeff_colWordDeg {R : Type*} [CommSemiring R] {n : ℕ} (r : Fin n → Fin n) :
    (permPoly R n).coeff (colWordDeg r) =
      if Function.Bijective r then 1 else 0 := by
  unfold permPoly
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      (∏ c : Fin n, (MvPolynomial.X (π c, c) : MvPolynomial (Fin n × Fin n) R)).coeff (colWordDeg r) =
        if (π : Fin n → Fin n) = r then 1 else 0 := by
    intro π
    rw [prod_X_eq_monomial_colWordDeg, MvPolynomial.coeff_monomial]
    by_cases h : (π : Fin n → Fin n) = r
    · simp [h]
    · have hne : colWordDeg (π : Fin n → Fin n) ≠ colWordDeg r :=
        fun hEq => h (colWordDeg_injective hEq)
      simp [h, hne]
  simp_rw [hterm]
  by_cases hbij : Function.Bijective r
  · simp only [hbij, ↓reduceIte]
    let π₀ : Equiv.Perm (Fin n) := Equiv.ofBijective r hbij
    rw [Finset.sum_eq_single π₀]
    · simp [π₀]
    · intro π _ hne
      have hfn : (π : Fin n → Fin n) ≠ r := by
        intro hEq
        apply hne
        apply Equiv.ext
        intro c
        exact congrFun hEq c
      simp [hfn]
    · intro h; exact absurd (Finset.mem_univ π₀) h
  · simp only [hbij, ↓reduceIte]
    refine Finset.sum_eq_zero ?_
    intro π _
    have hfn : (π : Fin n → Fin n) ≠ r := by
      intro hEq
      exact hbij (hEq ▸ π.bijective)
    simp [hfn]

/-- Any monomial not of the form `colWordDeg r` has coefficient `0` in `permPoly`. -/
theorem permPoly_coeff_of_not_colWord {R : Type*} [CommSemiring R] {n : ℕ}
    (d : (Fin n × Fin n) →₀ ℕ) (hd : ∀ r : Fin n → Fin n, d ≠ colWordDeg r) :
    (permPoly R n).coeff d = 0 := by
  unfold permPoly
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero ?_
  intro π _
  rw [prod_X_eq_monomial_colWordDeg, MvPolynomial.coeff_monomial]
  have hne : colWordDeg (π : Fin n → Fin n) ≠ d := Ne.symm (hd π)
  simp only [hne, ↓reduceIte]

/-- Sign `(-1)^[σ (i - 1)]` for row `i : Fin n` and sign vector `σ : Fin (n - 1) → Bool`. -/
def curveASign {n : ℕ} (σ : Fin (n - 1) → Bool) (i : Fin n) : ℤ :=
  if h : i.val = 0 then 1 else if σ ⟨i.val - 1, by omega⟩ then -1 else 1

/-- Exponent `w_i`: `0` for `i = 0`, `2^(i - 1)` for `1 ≤ i ≤ n - 1`. -/
def curveAExp (n : ℕ) (i : Fin n) : ℕ :=
  if i.val = 0 then 0 else 2 ^ (i.val - 1)

/-- Parity sign `(-1)^|A|` for `σ : Fin (n - 1) → Bool`. -/
def curveAParity {n : ℕ} (σ : Fin (n - 1) → Bool) : ℤ :=
  ∏ j : Fin (n - 1), if σ j then (-1 : ℤ) else 1

/-- Curve A slot polynomial `L_{A, c}(t) ∈ K[t][X_{r,c}]`. -/
noncomputable def curveASlot (K : Type*) [Field K] (n : ℕ)
    (σ : Fin (n - 1) → Bool) (c : Fin n) :
    MvPolynomial (Fin n × Fin n) K[X] :=
  ∑ i : Fin n,
    MvPolynomial.C ((curveASign σ i : K[X]) * (Polynomial.X : K[X]) ^ (curveAExp n i)) *
      MvPolynomial.X (i, c)

/-- Curve A parent polynomial `F_A(t) = ∏_c L_{A, c}(t) ∈ K[t][X_{r,c}]`. -/
noncomputable def curveAParent (K : Type*) [Field K] (n : ℕ)
    (σ : Fin (n - 1) → Bool) :
    MvPolynomial (Fin n × Fin n) K[X] :=
  ∏ c : Fin n, curveASlot K n σ c

/-- Curve A rational weight `λ_A(t) = (-1)^|A| / (G_n * t^(G_n - 1)) ∈ K(t)`. -/
noncomputable def curveAWeight (K : Type*) [Field K] (n : ℕ)
    (σ : Fin (n - 1) → Bool) : RatFunc K :=
  ((curveAParity σ : RatFunc K)) /
    ((glynnG n : RatFunc K) * (algebraMap K[X] (RatFunc K) ((Polynomial.X : K[X]) ^ (glynnG n - 1))))

/-- Sum of exponents `∑_{i=1}^{n-1} 2^(i - 1) = 2^(n - 1) - 1 = G_n - 1`. -/
theorem sum_curveAExp_univ {n : ℕ} (hn : 1 ≤ n) :
    (∑ i : Fin n, curveAExp n i) = glynnG n - 1 := by
  unfold curveAExp glynnG
  have hsum :
      (∑ i : Fin n, if i.val = 0 then 0 else 2 ^ (i.val - 1)) =
        ∑ m ∈ Finset.range (n - 1), 2 ^ m := by
    have hsplit :
        (∑ i : Fin n, if i.val = 0 then 0 else 2 ^ (i.val - 1)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≠ 0), 2 ^ (i.val - 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro i _; by_cases h : i.val = 0 <;> simp [h]
    rw [hsplit]
    refine Finset.sum_bij (fun i _ => i.val - 1) ?_ ?_ ?_ ?_
    · intro i hi
      have hne : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ hEq
      have h1 : i₁.val ≠ 0 := (Finset.mem_filter.mp hi₁).2
      have h2 : i₂.val ≠ 0 := (Finset.mem_filter.mp hi₂).2
      exact Fin.ext (by omega)
    · intro m hm
      have hm' : m < n - 1 := Finset.mem_range.mp hm
      have hm1 : m + 1 < n := by omega
      have hne0 : (⟨m + 1, hm1⟩ : Fin n).val ≠ 0 := by dsimp; omega
      refine ⟨⟨m + 1, hm1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩, by simp⟩
    · intro _ _; rfl
  rw [hsum]
  have hgeom : ∀ k : ℕ, (∑ m ∈ Finset.range k, 2 ^ m) + 1 = 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have := hgeom (n - 1)
  omega

/-- Key combinatorics lemma for Curve A: if every nonzero row `1 ≤ i ≤ n - 1` appears an odd
number of times in `r : Fin n → Fin n`, then `r` is bijective. -/
theorem bijective_of_all_pos_rows_odd {n : ℕ} (r : Fin n → Fin n)
    (hodd : ∀ j : Fin (n - 1), Odd (Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card) :
    Function.Bijective r := by
  have hge1 : ∀ j : Fin (n - 1),
      1 ≤ (Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card := by
    intro j
    rcases hodd j with ⟨t, ht⟩
    omega
  have hsum_all :
      (∑ i : Fin n, (Finset.univ.filter (fun c : Fin n => r c = i)).card) = n := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := r) (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin n)))
      (fun _ _ => Finset.mem_univ _)
    simpa using h.symm
  have hcard_eq1 : ∀ j : Fin (n - 1),
      (Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card = 1 := by
    intro j0
    by_contra hne
    rcases hodd j0 with ⟨t, ht⟩
    have hge3 : 3 ≤ (Finset.univ.filter (fun c : Fin n => r c = ⟨j0.val + 1, by omega⟩)).card := by
      omega
    have hsum_pos :
        (∑ j : Fin (n - 1), (Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card) ≤ n := by
      calc (∑ j : Fin (n - 1), (Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card)
          = ∑ i ∈ (Finset.univ : Finset (Fin (n - 1))).image (fun j : Fin (n - 1) => (⟨j.val + 1, by omega⟩ : Fin n)),
              (Finset.univ.filter (fun c : Fin n => r c = i)).card := by
            rw [Finset.sum_image]
            intro a _ b _ hEq
            exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
        _ ≤ ∑ i : Fin n, (Finset.univ.filter (fun c : Fin n => r c = i)).card :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = n := hsum_all
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (n - 1)))
      (fun j : Fin (n - 1) => (Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card)
      (Finset.mem_univ j0)
    have hrest : (Finset.univ.erase j0).card ≤
        ∑ j ∈ Finset.univ.erase j0,
          (Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card := by
      calc (Finset.univ.erase j0).card
          = ∑ _j ∈ Finset.univ.erase j0, 1 := by simp
        _ ≤ ∑ j ∈ Finset.univ.erase j0,
            (Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card :=
          Finset.sum_le_sum (fun j _ => hge1 j)
    have hcard_erase : (Finset.univ.erase j0).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_fin]
      have : 0 < n - 1 := Fin.pos j0
      omega
    have hn2 : 2 ≤ n := by
      have : 0 < n - 1 := Fin.pos j0
      omega
    omega
  have hsurj : Function.Surjective r := by
    intro i
    by_cases hi : i.val = 0
    · have hzero_card : (Finset.univ.filter (fun c : Fin n => r c = i)).card = 1 := by
        have hpos_sum :
            (∑ j : Fin (n - 1),
              (Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card) = n - 1 := by
          simp [hcard_eq1]
        have hunion :
            (Finset.univ : Finset (Fin n)) =
              insert i ((Finset.univ : Finset (Fin (n - 1))).image
                (fun j : Fin (n - 1) => (⟨j.val + 1, by omega⟩ : Fin n))) := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
          by_cases hx : x.val = 0
          · left; exact Fin.ext (by omega)
          · right; exact ⟨⟨x.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
        have hnotmem : i ∉ (Finset.univ : Finset (Fin (n - 1))).image
            (fun j : Fin (n - 1) => (⟨j.val + 1, by omega⟩ : Fin n)) := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro j hEq
          have := congrArg Fin.val hEq
          dsimp at this; omega
        have hsplit_sum :
            (∑ x : Fin n, (Finset.univ.filter (fun c : Fin n => r c = x)).card) =
              (Finset.univ.filter (fun c : Fin n => r c = i)).card +
              ∑ j : Fin (n - 1),
                (Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card := by
          conv_lhs => arg 1; rw [hunion]
          rw [Finset.sum_insert hnotmem, Finset.sum_image]
          intro a _ b _ hEq
          exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
        have hn1 : 1 ≤ n := Fin.pos i
        omega
      have hne : (Finset.univ.filter (fun c : Fin n => r c = i)).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hne with ⟨c, hc⟩
      exact ⟨c, (Finset.mem_filter.mp hc).2⟩
    · have hne : (Finset.univ.filter (fun c : Fin n => r c = ⟨i.val - 1 + 1, by omega⟩)).Nonempty :=
        Finset.card_pos.mp (by rw [hcard_eq1 ⟨i.val - 1, by omega⟩]; omega)
      rcases hne with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hval := (Finset.mem_filter.mp hc).2
      rw [hval]
      exact Fin.ext (by dsimp; omega)
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- Expansion of `curveAParent` into column-word monomials. -/
theorem curveAParent_eq_sum (K : Type*) [Field K] (n : ℕ) (σ : Fin (n - 1) → Bool) :
    curveAParent K n σ =
      ∑ r : Fin n → Fin n,
        MvPolynomial.monomial (colWordDeg r)
          (∏ c : Fin n, ((curveASign σ (r c) : K[X]) * (Polynomial.X : K[X]) ^ (curveAExp n (r c)))) := by
  unfold curveAParent curveASlot
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [Finset.prod_mul_distrib, ← map_prod, prod_X_eq_monomial_colWordDeg,
    MvPolynomial.C_mul_monomial, mul_one]

/-- Parity-weighted sum of `∏ c, curveASign σ (r c)` over all `σ : Fin (n - 1) → Bool`
equals `2^(n - 1)` when `r` is bijective and `0` otherwise. -/
theorem sum_curveAParity_mul_signs {n : ℕ} (hn : 1 ≤ n) (r : Fin n → Fin n) :
    (∑ σ : Fin (n - 1) → Bool, curveAParity σ * ∏ c : Fin n, curveASign σ (r c)) =
      if Function.Bijective r then (glynnG n : ℤ) else 0 := by
  have hprod : ∀ σ : Fin (n - 1) → Bool,
      curveAParity σ * (∏ c : Fin n, curveASign σ (r c)) =
        ∏ j : Fin (n - 1),
          (if σ j then (-1 : ℤ) else 1) ^
            ((Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card + 1) := by
    intro σ
    unfold curveAParity
    have hsplit :
        (∏ c : Fin n, curveASign σ (r c)) =
          ∏ j : Fin (n - 1),
            (if σ j then (-1 : ℤ) else 1) ^
              (Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card := by
      have hfib := Finset.prod_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin n)))
        (g := r) (f := fun c => curveASign σ (r c)) (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      have hzero : (∏ c ∈ Finset.univ.filter (fun c : Fin n => r c = ⟨0, by omega⟩),
          curveASign σ (r c)) = 1 := by
        refine Finset.prod_eq_one ?_
        intro c hc
        have hrc := (Finset.mem_filter.mp hc).2
        simp [curveASign, hrc]
      have hunion :
          (Finset.univ : Finset (Fin n)) =
            insert ⟨0, by omega⟩ ((Finset.univ : Finset (Fin (n - 1))).image
              (fun j : Fin (n - 1) => (⟨j.val + 1, by omega⟩ : Fin n))) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        by_cases hx : x.val = 0
        · left; exact Fin.ext hx
        · right; exact ⟨⟨x.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      have hnotmem : (⟨0, by omega⟩ : Fin n) ∉
          (Finset.univ : Finset (Fin (n - 1))).image
            (fun j : Fin (n - 1) => (⟨j.val + 1, by omega⟩ : Fin n)) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hEq
        have := congrArg Fin.val hEq
        dsimp at this; omega
      conv_lhs => arg 1; rw [hunion]
      rw [Finset.prod_insert hnotmem, hzero, one_mul, Finset.prod_image]
      · refine Finset.prod_congr rfl ?_
        intro j _
        have hconst : ∀ c ∈ Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩),
            curveASign σ (r c) = if σ j then (-1 : ℤ) else 1 := by
          intro c hc
          have hrc := (Finset.mem_filter.mp hc).2
          rw [hrc]
          unfold curveASign
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
            Fin.eta]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      · intro a _ b _ hEq
        exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
    rw [hsplit, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    rw [pow_succ']
  simp_rw [hprod]
  have hps :
      (∑ σ : Fin (n - 1) → Bool,
        ∏ j : Fin (n - 1),
          (if σ j then (-1 : ℤ) else 1) ^
            ((Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card + 1)) =
      ∏ j : Fin (n - 1),
        ∑ b : Bool,
          (if b then (-1 : ℤ) else 1) ^
            ((Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card + 1) := by
    exact (Fintype.prod_sum (fun (j : Fin (n - 1)) (b : Bool) =>
      (if b then (-1 : ℤ) else 1) ^
        ((Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card + 1))).symm
  rw [hps]
  have hbool : ∀ k : ℕ, (∑ b : Bool, (if b then (-1 : ℤ) else 1) ^ (k + 1)) =
      if Odd k then 2 else 0 := by
    intro k
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_pow]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hnot : ¬ Odd (m + m) := by rw [Nat.not_odd_iff_even]; exact ⟨m, rfl⟩
      simp only [hnot, ↓reduceIte]
      have hpow : (-1 : ℤ) ^ (m + m + 1) = -1 := by
        rw [pow_succ, ← two_mul, pow_mul]; norm_num
      rw [hpow]; norm_num
    · have hodd' : Odd (2 * m + 1) := ⟨m, rfl⟩
      simp only [hodd', ↓reduceIte]
      have hpow : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
        have heq : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [heq, pow_mul]; norm_num
      rw [hpow]; norm_num
  simp_rw [hbool]
  by_cases hbij : Function.Bijective r
  · simp only [hbij, ↓reduceIte]
    have h1 : ∀ j : Fin (n - 1),
        Odd (Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩)).card := by
      intro j
      rcases hbij.2 ⟨j.val + 1, by omega⟩ with ⟨c₀, hc₀⟩
      have hset : Finset.univ.filter (fun c : Fin n => r c = ⟨j.val + 1, by omega⟩) = {c₀} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hbij.1 (h.trans hc₀.symm), fun h => h ▸ hc₀⟩
      rw [hset, Finset.card_singleton]
      exact ⟨0, rfl⟩
    simp [h1, glynnG]
  · simp only [hbij, ↓reduceIte]
    have hex : ∃ j₀ : Fin (n - 1),
        ¬ Odd (Finset.univ.filter (fun c : Fin n => r c = ⟨j₀.val + 1, by omega⟩)).card := by
      by_contra hall
      exact hbij (bijective_of_all_pos_rows_odd r (fun j => by
        by_contra hno; exact hall ⟨j, hno⟩))
    rcases hex with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp only [hj₀, ↓reduceIte])

/-- Exact polynomial-level Curve A identity in `K[t][X_{r,c}]` before dividing by `G_n t^(G_n - 1)`:
`∑_σ (-1)^|σ| F_σ(t) = G_n t^(G_n - 1) · perm_n` for every field `K` and every `n ≥ 1`. -/
theorem curveA_weighted_sum_poly (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    (∑ σ : Fin (n - 1) → Bool,
      MvPolynomial.C (curveAParity σ : K[X]) * curveAParent K n σ) =
      MvPolynomial.C ((glynnG n : K[X]) * (Polynomial.X : K[X]) ^ (glynnG n - 1)) *
        permPoly K[X] n := by
  apply MvPolynomial.ext
  intro d
  simp_rw [curveAParent_eq_sum]
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  have h_lhs :
      (∑ σ : Fin (n - 1) → Bool,
        (MvPolynomial.C (curveAParity σ : K[X]) *
          ∑ r : Fin n → Fin n,
            MvPolynomial.monomial (colWordDeg r)
              (∏ c : Fin n, (curveASign σ (r c) : K[X]) * (Polynomial.X : K[X]) ^ curveAExp n (r c))).coeff d) =
        ∑ r : Fin n → Fin n,
          if colWordDeg r = d then
            ((∑ σ : Fin (n - 1) → Bool, curveAParity σ * ∏ c : Fin n, curveASign σ (r c)) : ℤ) *
              (Polynomial.X : K[X]) ^ (∑ c : Fin n, curveAExp n (r c))
          else 0 := by
    have h1 : ∀ σ : Fin (n - 1) → Bool,
        (MvPolynomial.C (curveAParity σ : K[X]) *
          ∑ r : Fin n → Fin n,
            MvPolynomial.monomial (colWordDeg r)
              (∏ c : Fin n, (curveASign σ (r c) : K[X]) * (Polynomial.X : K[X]) ^ curveAExp n (r c))).coeff d =
          ∑ r : Fin n → Fin n,
            if colWordDeg r = d then
              ((curveAParity σ * ∏ c : Fin n, curveASign σ (r c) : ℤ) : K[X]) *
                (Polynomial.X : K[X]) ^ (∑ c : Fin n, curveAExp n (r c))
            else 0 := by
      intro σ
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [MvPolynomial.coeff_monomial]
      by_cases hEq : colWordDeg r = d
      · simp only [hEq, ↓reduceIte, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        push_cast
        ring
      · simp [hEq]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro r _
    by_cases hEq : colWordDeg r = d
    · simp only [hEq, ↓reduceIte]
      rw [← Finset.sum_mul]
      push_cast
      rfl
    · simp [hEq]
  rw [h_lhs]
  by_cases hcol : ∃ r : Fin n → Fin n, colWordDeg r = d
  · rcases hcol with ⟨r, rfl⟩
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte, permPoly_coeff_colWordDeg, sum_curveAParity_mul_signs hn r]
      by_cases hbij : Function.Bijective r
      · simp only [hbij, ↓reduceIte, mul_one]
        have hexp : (∑ c : Fin n, curveAExp n (r c)) = glynnG n - 1 := by
          have heq := Equiv.sum_comp (Equiv.ofBijective r hbij) (curveAExp n)
          simpa [Equiv.ofBijective_apply] using heq.trans (sum_curveAExp_univ hn)
        rw [hexp]
        norm_cast
      · simp only [hbij, ↓reduceIte, Int.cast_zero, zero_mul, mul_zero]
    · intro r' _ hne
      have hne' : colWordDeg r' ≠ colWordDeg r := fun h => hne (colWordDeg_injective h)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ r) h
  · have hnot : ∀ r : Fin n → Fin n, colWordDeg r ≠ d := fun r hEq => hcol ⟨r, hEq⟩
    rw [permPoly_coeff_of_not_colWord d (fun r => Ne.symm (hnot r)), mul_zero]
    refine Finset.sum_eq_zero ?_
    intro r _
    simp only [hnot r, ↓reduceIte]

/-- Full generic identity of Curve A over `RatFunc K` for every characteristic-zero field `K`
and every `n ≥ 2`: `∑_A λ_A(t) F_A(t) = perm_n`. -/
theorem curveA_generic_identity (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    (∑ σ : Fin (n - 1) → Bool,
      MvPolynomial.C (curveAWeight K n σ) *
        MvPolynomial.map (algebraMap K[X] (RatFunc K)) (curveAParent K n σ)) =
      permPoly (RatFunc K) n := by
  let denom : RatFunc K :=
    (glynnG n : RatFunc K) *
      (algebraMap K[X] (RatFunc K) ((Polynomial.X : K[X]) ^ (glynnG n - 1)))
  have hGne : (glynnG n : RatFunc K) ≠ 0 := by
    have hpos : 0 < glynnG n := Nat.pos_of_ne_zero (by unfold glynnG; positivity)
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hXne : (algebraMap K[X] (RatFunc K) ((Polynomial.X : K[X]) ^ (glynnG n - 1))) ≠ 0 := by
    intro h0
    have h1 : ((Polynomial.X : K[X]) ^ (glynnG n - 1)) = 0 :=
      (IsFractionRing.injective K[X] (RatFunc K)) (by simpa using h0)
    exact pow_ne_zero _ Polynomial.X_ne_zero h1
  have hdenom_ne : denom ≠ 0 := mul_ne_zero hGne hXne
  have hpoly := congrArg (MvPolynomial.map (algebraMap K[X] (RatFunc K)))
    (curveA_weighted_sum_poly K (by omega : 1 ≤ n))
  rw [map_sum, map_mul, MvPolynomial.map_C] at hpoly
  have hperm_map :
      MvPolynomial.map (algebraMap K[X] (RatFunc K)) (permPoly K[X] n) =
        permPoly (RatFunc K) n := by
    unfold permPoly
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro π _
    rw [map_prod]
    refine Finset.prod_congr rfl ?_
    intro c _
    rw [MvPolynomial.map_X]
  rw [hperm_map] at hpoly
  have hdenom_eq :
      (algebraMap K[X] (RatFunc K)) ((glynnG n : K[X]) * (Polynomial.X : K[X]) ^ (glynnG n - 1)) =
        denom := by
    simp [denom]
  rw [hdenom_eq] at hpoly
  calc
    (∑ σ : Fin (n - 1) → Bool,
      MvPolynomial.C (curveAWeight K n σ) *
        MvPolynomial.map (algebraMap K[X] (RatFunc K)) (curveAParent K n σ))
        = MvPolynomial.C denom⁻¹ *
            ∑ σ : Fin (n - 1) → Bool,
              MvPolynomial.map (algebraMap K[X] (RatFunc K))
                (MvPolynomial.C (curveAParity σ : K[X]) * curveAParent K n σ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro σ _
          rw [map_mul, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
          congr 2
          unfold curveAWeight
          simp only [denom, div_eq_inv_mul, map_intCast]
    _ = MvPolynomial.C denom⁻¹ * (MvPolynomial.C denom * permPoly (RatFunc K) n) := by
          rw [hpoly]
    _ = permPoly (RatFunc K) n := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdenom_ne, map_one, one_mul]

/-- Specialize coefficients of `K[t][X]` at `t = 0`. -/
noncomputable def evalZeroPoly (K : Type*) [Field K] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) K[X] →+* MvPolynomial (Fin n × Fin n) K :=
  MvPolynomial.map (Polynomial.evalRingHom (0 : K))

/-- Curve A full collision at `t = 0`: every one of the `2^(n - 1)` parents specializes to
the exact same row-0 product `∏_c X_{0, c}`. -/
theorem curveA_specializes_to_row0_prod (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n)
    (σ : Fin (n - 1) → Bool) :
    evalZeroPoly K n (curveAParent K n σ) =
      ∏ c : Fin n, (MvPolynomial.X (⟨0, hn⟩, c) : MvPolynomial (Fin n × Fin n) K) := by
  unfold evalZeroPoly curveAParent curveASlot
  rw [map_prod]
  refine Finset.prod_congr rfl ?_
  intro c _
  rw [map_sum]
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    simp [curveASign, curveAExp]
  · intro i _ hne
    have hival : i.val ≠ 0 := fun h0 => hne (Fin.ext h0)
    rw [map_mul, MvPolynomial.map_C]
    have hexp_pos : 0 < curveAExp n i := by
      unfold curveAExp
      simp only [hival, ↓reduceIte]
      positivity
    have hev0 : Polynomial.evalRingHom (0 : K)
        ((curveASign σ i : K[X]) * (Polynomial.X : K[X]) ^ curveAExp n i) = 0 := by
      simp [zero_pow (Nat.ne_of_gt hexp_pos)]
    rw [hev0, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Clearing poles by `t^(G_n - 1)` makes the leading sum at `t = 0` vanish for `n ≥ 2`. -/
theorem curveA_pole_cleared_sum_vanishes (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    evalZeroPoly K n
      (∑ σ : Fin (n - 1) → Bool,
        MvPolynomial.C (curveAParity σ : K[X]) * curveAParent K n σ) = 0 := by
  rw [curveA_weighted_sum_poly K (by omega : 1 ≤ n)]
  unfold evalZeroPoly
  rw [map_mul, MvPolynomial.map_C]
  have hpos : 0 < glynnG n - 1 := by
    unfold glynnG
    have : 2 ≤ 2 ^ (n - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hev : Polynomial.evalRingHom (0 : K)
      ((glynnG n : K[X]) * (Polynomial.X : K[X]) ^ (glynnG n - 1)) = 0 := by
    simp [zero_pow (Nat.ne_of_gt hpos)]
  rw [hev, map_zero, zero_mul]

/-! ## Section 1.5: Curve B — Regular Perturbation, Vandermonde Rank, and `D_* < 0` (Eq. (10)) -/

/-- Integer mask `a(σ) = ∑_{j : σ j} 2^j < 2^(n - 1)` of a sign vector `σ`. -/
def signMask {n : ℕ} (σ : Fin (n - 1) → Bool) : ℕ :=
  ∑ j : Fin (n - 1), if σ j then 2 ^ j.val else 0

/-- `signMask` is strictly less than `G_n = 2^(n - 1)`. -/
theorem signMask_lt_glynnG {n : ℕ} (σ : Fin (n - 1) → Bool) :
    signMask σ < glynnG n := by
  have hEq : signMask σ = subsetMask (Finset.univ.filter (fun j : Fin (n - 1) => σ j = true)) := by
    unfold signMask subsetMask
    rw [Finset.sum_filter]
  rw [hEq]
  exact subsetMask_lt_pow _

/-- `signMask` is injective on `Fin (n - 1) → Bool`. -/
theorem signMask_injective {n : ℕ} : Function.Injective (@signMask n) := by
  intro σ₁ σ₂ hEq
  have h1 : signMask σ₁ = subsetMask (Finset.univ.filter (fun j : Fin (n - 1) => σ₁ j = true)) := by
    unfold signMask subsetMask; rw [Finset.sum_filter]
  have h2 : signMask σ₂ = subsetMask (Finset.univ.filter (fun j : Fin (n - 1) => σ₂ j = true)) := by
    unfold signMask subsetMask; rw [Finset.sum_filter]
  have hset := subsetMask_injective (h1.symm.trans (hEq.trans h2))
  ext j
  have hm := Finset.ext_iff.mp hset j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  cases hσ1 : σ₁ j <;> cases hσ2 : σ₂ j <;> simp_all

/-- Base-`n` integer encoding `e(w) = ∑_{c ∈ J} w(c) · n^c` of a column word `w : J → Fin n`. -/
def baseNEncode {n : ℕ} (J : Finset (Fin n)) (w : J → Fin n) : ℕ :=
  ∑ c : J, (w c).val * n ^ c.1.val

/-- Upper bound on a base-`n` digit expansion of length `m`. -/
theorem baseN_sum_lt_pow (n : ℕ) (f : ℕ → ℕ) :
    ∀ m : ℕ, (∀ k < m, f k < n) → (∑ k ∈ Finset.range m, f k * n ^ k) < n ^ m
  | 0, _ => by simp
  | u + 1, hfl => by
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := baseN_sum_lt_pow n f u (fun k hk => hfl k (Nat.lt_trans hk (Nat.lt_succ_self u)))
    have h2 : f u + 1 ≤ n := hfl u (Nat.lt_succ_self u)
    have h3 : (f u + 1) * n ^ u ≤ n * n ^ u := Nat.mul_le_mul_right _ h2
    linarith

/-- Base-`n` column-word encoding is injective for any column subset `J ⊆ Fin n`. -/
theorem baseNEncode_injective {n : ℕ} (J : Finset (Fin n)) :
    Function.Injective (baseNEncode J) := by
  intro w₁ w₂ hEq
  let f₁ : ℕ → ℕ := fun k => if hk : k < n then if hJ : ⟨k, hk⟩ ∈ J then (w₁ ⟨⟨k, hk⟩, hJ⟩).val else 0 else 0
  let f₂ : ℕ → ℕ := fun k => if hk : k < n then if hJ : ⟨k, hk⟩ ∈ J then (w₂ ⟨⟨k, hk⟩, hJ⟩).val else 0 else 0
  have hlt1 : ∀ k, k < n → f₁ k < n := by
    intro k hk
    dsimp only [f₁]
    simp only [hk, ↓reduceDIte]
    split_ifs
    · exact (w₁ _).isLt
    · omega
  have hlt2 : ∀ k, k < n → f₂ k < n := by
    intro k hk
    dsimp only [f₂]
    simp only [hk, ↓reduceDIte]
    split_ifs
    · exact (w₂ _).isLt
    · omega
  have hsum : ∀ (f : ℕ → ℕ) (w : J → Fin n),
      (∀ k, f k = if hk : k < n then if hJ : ⟨k, hk⟩ ∈ J then (w ⟨⟨k, hk⟩, hJ⟩).val else 0 else 0) →
      (∑ k ∈ Finset.range n, f k * n ^ k) = baseNEncode J w := by
    intro f w hf
    unfold baseNEncode
    have h1 :
        (∑ k ∈ Finset.range n, f k * n ^ k) =
          ∑ c : Fin n, (if hJ : c ∈ J then (w ⟨c, hJ⟩).val * n ^ c.val else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl ?_
      intro c _
      rw [hf c.val]
      simp only [c.isLt, ↓reduceDIte]
      split_ifs with hJ
      · rfl
      · simp
    rw [h1]
    have h2 :
        (∑ c : Fin n, if hJ : c ∈ J then (w ⟨c, hJ⟩).val * n ^ c.val else 0) =
          ∑ c : J, (w c).val * n ^ c.1.val := by
      rw [← Finset.sum_filter_of_ne (p := fun c : Fin n => c ∈ J)]
      · refine Finset.sum_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro c₁ _ c₂ _ h; exact congrArg Subtype.val h
        · intro b _; exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
        · intro c hc
          have hJ : c ∈ J := (Finset.mem_filter.mp hc).2
          simp only [hJ, ↓reduceDIte]
      · intro c _ hne
        by_contra hnot
        simp only [hnot, ↓reduceDIte] at hne
        exact hne rfl
    rw [h2]
  have hsumEq : (∑ k ∈ Finset.range n, f₁ k * n ^ k) = ∑ k ∈ Finset.range n, f₂ k * n ^ k := by
    rw [hsum f₁ w₁ (fun _ => rfl), hsum f₂ w₂ (fun _ => rfl), hEq]
  have hdigits : ∀ m ≤ n,
      (∑ k ∈ Finset.range m, f₁ k * n ^ k) = (∑ k ∈ Finset.range m, f₂ k * n ^ k) →
      ∀ k < m, f₁ k = f₂ k := by
    intro m
    induction m with
    | zero => intro _ _ k hk; omega
    | succ t ih =>
      intro ht heq
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at heq
      have hb1 := baseN_sum_lt_pow n f₁ t (fun k hk => hlt1 k (by omega))
      have hb2 := baseN_sum_lt_pow n f₂ t (fun k hk => hlt2 k (by omega))
      have htop : f₁ t = f₂ t := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hstep : f₁ t * n ^ t + n ^ t ≤ f₂ t * n ^ t := by
            have := Nat.mul_le_mul_right (n ^ t) hlt
            linarith
          omega
        · have hstep : f₂ t * n ^ t + n ^ t ≤ f₁ t * n ^ t := by
            have := Nat.mul_le_mul_right (n ^ t) hgt
            linarith
          omega
      have hrest : (∑ k ∈ Finset.range t, f₁ k * n ^ k) = ∑ k ∈ Finset.range t, f₂ k * n ^ k := by
        rw [htop] at heq; omega
      intro k hk
      by_cases hkt : k < t
      · exact ih (by omega) hrest k hkt
      · have : k = t := by omega
        subst this; exact htop
  have hall := hdigits n le_rfl hsumEq
  funext ⟨c, hc⟩
  apply Fin.ext
  have hfc := hall c.val c.isLt
  dsimp only [f₁, f₂] at hfc
  simp only [c.isLt, hc, ↓reduceDIte] at hfc
  exact hfc

/-- Curve B Vandermonde leading-coefficient matrix for `G_n` chosen distinct column words
on a `j`-column block `J` (`|J| = j`, `n^j ≥ G_n`) over any characteristic-zero field `K`. -/
noncomputable def curveBVandermondeMatrix (K : Type*) [Field K] {n : ℕ}
    (J : Finset (Fin n)) (words : Fin (glynnG n) → (J → Fin n)) :
    Matrix (Fin (glynnG n)) (Fin (glynnG n)) K :=
  Matrix.vandermonde (fun s : Fin (glynnG n) => ((2 ^ baseNEncode J (words s) : ℕ) : K))

/-- Curve B leading-coefficient Vandermonde determinant is nonzero over every
characteristic-zero field `K` whenever the `G_n` chosen words are distinct. -/
theorem curveB_vandermonde_det_ne_zero (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (J : Finset (Fin n)) (words : Fin (glynnG n) → (J → Fin n))
    (hinj : Function.Injective words) :
    (curveBVandermondeMatrix K J words).det ≠ 0 := by
  unfold curveBVandermondeMatrix
  rw [Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro i _
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j hj
  have hij : i < j := Finset.mem_Ioi.mp hj
  have hne_w : words j ≠ words i := fun h => ne_of_gt hij (hinj h)
  have hne_e : baseNEncode J (words j) ≠ baseNEncode J (words i) :=
    fun h => hne_w (baseNEncode_injective J h)
  have hne_pow : (2 : ℕ) ^ baseNEncode J (words j) ≠ 2 ^ baseNEncode J (words i) := by
    intro h
    exact hne_e (Nat.pow_right_injective (by omega : 2 ≤ 2) h)
  exact sub_ne_zero.mpr (by exact_mod_cast hne_pow)

/-- For every `n ≥ 4`, any central column block `J` (`|J| = ⌊n/2⌋` or `n - ⌊n/2⌋`) has at least
`G_n = 2^(n - 1)` distinct column words, yielding an explicit injective choice `words` whose
Curve B Vandermonde matrix is nonsingular (`det ≠ 0`, full rank `G_n`). -/
theorem curveB_central_block_full_rank (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 4 ≤ n)
    (J : Finset (Fin n)) (hJ : J.card = halfR n ∨ J.card = halfH n) :
    ∃ words : Fin (glynnG n) → (J → Fin n),
      Function.Injective words ∧ (curveBVandermondeMatrix K J words).det ≠ 0 := by
  have hcard : glynnG n ≤ Fintype.card (J → Fin n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rcases hJ with h | h
    · rw [h]; exact vandermonde_capacity_all_ge4 hn
    · rw [h]
      have hrle : halfR n ≤ halfH n := by unfold halfR halfH; omega
      exact le_trans (vandermonde_capacity_all_ge4 hn)
        (Nat.pow_le_pow_right (by omega) hrle)
  have hle : Fintype.card (Fin (glynnG n)) ≤ Fintype.card (J → Fin n) := by
    simpa using hcard
  rcases Function.Embedding.nonempty_of_card_le hle with ⟨emb⟩
  exact ⟨emb, emb.injective, curveB_vandermonde_det_ne_zero K J emb emb.injective⟩

/-- Curve B perturbed slot `L^B_{A, c}(t) = L_{A, c}(t) + t^(G_n) ∑_i 2^(a·i·n^c) X_{i,c}`
in `K[t][X_{r,c}]`. -/
noncomputable def curveBSlot (K : Type*) [Field K] (n : ℕ)
    (σ : Fin (n - 1) → Bool) (c : Fin n) :
    MvPolynomial (Fin n × Fin n) K[X] :=
  curveASlot K n σ c +
    MvPolynomial.C ((Polynomial.X : K[X]) ^ (glynnG n)) *
      ∑ i : Fin n,
        MvPolynomial.C (((2 ^ (signMask σ * i.val * n ^ c.val) : ℕ) : K[X])) *
          MvPolynomial.X (i, c)

/-- Curve B parent `F^B_A(t) = ∏_c L^B_{A, c}(t) ∈ K[t][X_{r,c}]`. -/
noncomputable def curveBParent (K : Type*) [Field K] (n : ℕ)
    (σ : Fin (n - 1) → Bool) :
    MvPolynomial (Fin n × Fin n) K[X] :=
  ∏ c : Fin n, curveBSlot K n σ c

/-- Divisibility of every perturbation difference `F^B_σ(t) - F_σ(t)` by `t^(G_n)`. -/
theorem curveBParent_sub_curveAParent_dvd (K : Type*) [Field K] (n : ℕ)
    (σ : Fin (n - 1) → Bool) :
    ∃ R : MvPolynomial (Fin n × Fin n) K[X],
      curveBParent K n σ - curveAParent K n σ =
        MvPolynomial.C ((Polynomial.X : K[X]) ^ (glynnG n)) * R := by
  unfold curveBParent curveAParent
  have hgen : ∀ s : Finset (Fin n),
      ∃ R : MvPolynomial (Fin n × Fin n) K[X],
        (∏ c ∈ s, curveBSlot K n σ c) - (∏ c ∈ s, curveASlot K n σ c) =
          MvPolynomial.C ((Polynomial.X : K[X]) ^ (glynnG n)) * R := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      exact ⟨0, by simp⟩
    | cons a s ha ih =>
      rcases ih with ⟨R, hR⟩
      let δa : MvPolynomial (Fin n × Fin n) K[X] :=
        ∑ i : Fin n,
          MvPolynomial.C (((2 ^ (signMask σ * i.val * n ^ a.val) : ℕ) : K[X])) *
            MvPolynomial.X (i, a)
      have hBa : curveBSlot K n σ a =
          curveASlot K n σ a + MvPolynomial.C ((Polynomial.X : K[X]) ^ (glynnG n)) * δa := rfl
      refine ⟨curveASlot K n σ a * R + δa * (∏ c ∈ s, curveBSlot K n σ c), ?_⟩
      rw [Finset.prod_cons, Finset.prod_cons, hBa]
      have hdecomp :
          (curveASlot K n σ a + MvPolynomial.C ((Polynomial.X : K[X]) ^ (glynnG n)) * δa) *
              (∏ c ∈ s, curveBSlot K n σ c) -
            curveASlot K n σ a * (∏ c ∈ s, curveASlot K n σ c) =
          curveASlot K n σ a *
              ((∏ c ∈ s, curveBSlot K n σ c) - (∏ c ∈ s, curveASlot K n σ c)) +
            MvPolynomial.C ((Polynomial.X : K[X]) ^ (glynnG n)) *
              (δa * (∏ c ∈ s, curveBSlot K n σ c)) := by ring
      rw [hdecomp, hR]
      ring
  exact hgen Finset.univ

/-- Curve B regular limit theorem over any characteristic-zero field `K` and any `n ≥ 2`:
`Q_B(t) = ∑_σ λ_σ(t) F^B_σ(t)` is polynomial in `t` (`Q_B(t) ∈ K[t][X]`) and converges
exactly to `perm_n` at `t = 0`: `Q_B(0) = perm_n`. -/
theorem curveB_regular_limit_eq_perm (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    ∃ Q_B : MvPolynomial (Fin n × Fin n) K[X],
      MvPolynomial.map (algebraMap K[X] (RatFunc K)) Q_B =
        (∑ σ : Fin (n - 1) → Bool,
          MvPolynomial.C (curveAWeight K n σ) *
            MvPolynomial.map (algebraMap K[X] (RatFunc K)) (curveBParent K n σ)) ∧
      evalZeroPoly K n Q_B = permPoly K n := by
  have hdiff : ∀ σ : Fin (n - 1) → Bool,
      ∃ R : MvPolynomial (Fin n × Fin n) K[X],
        curveBParent K n σ = curveAParent K n σ + MvPolynomial.C ((Polynomial.X : K[X]) ^ glynnG n) * R := by
    intro σ
    rcases curveBParent_sub_curveAParent_dvd K n σ with ⟨R, hR⟩
    exact ⟨R, by linear_combination hR⟩
  choose R hR using hdiff
  let invG : K := ((glynnG n : K))⁻¹
  let Q_B : MvPolynomial (Fin n × Fin n) K[X] :=
    permPoly K[X] n +
      MvPolynomial.C (Polynomial.X : K[X]) *
        ∑ σ : Fin (n - 1) → Bool,
          MvPolynomial.C (Polynomial.C ((curveAParity σ : K) * invG)) * R σ
  refine ⟨Q_B, ?_, ?_⟩
  · have hXne : (algebraMap K[X] (RatFunc K) ((Polynomial.X : K[X]) ^ (glynnG n - 1))) ≠ 0 := by
      intro h0
      have h1 : ((Polynomial.X : K[X]) ^ (glynnG n - 1)) = 0 :=
        (IsFractionRing.injective K[X] (RatFunc K)) (by simpa using h0)
      exact pow_ne_zero _ Polynomial.X_ne_zero h1
    have hpowG : (Polynomial.X : K[X]) ^ glynnG n =
        (Polynomial.X : K[X]) * (Polynomial.X : K[X]) ^ (glynnG n - 1) := by
      have hpos : 1 ≤ glynnG n := by unfold glynnG; exact Nat.one_le_two_pow
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    have hsumB :
        (∑ σ : Fin (n - 1) → Bool,
          MvPolynomial.C (curveAWeight K n σ) *
            MvPolynomial.map (algebraMap K[X] (RatFunc K)) (curveBParent K n σ)) =
        (∑ σ : Fin (n - 1) → Bool,
          MvPolynomial.C (curveAWeight K n σ) *
            MvPolynomial.map (algebraMap K[X] (RatFunc K)) (curveAParent K n σ)) +
        (∑ σ : Fin (n - 1) → Bool,
          MvPolynomial.C (curveAWeight K n σ) *
            MvPolynomial.map (algebraMap K[X] (RatFunc K))
              (MvPolynomial.C ((Polynomial.X : K[X]) ^ glynnG n) * R σ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro σ _
      rw [hR σ, map_add, mul_add]
    rw [hsumB, curveA_generic_identity K hn]
    have hperm_map :
        MvPolynomial.map (algebraMap K[X] (RatFunc K)) (permPoly K[X] n) =
          permPoly (RatFunc K) n := by
      unfold permPoly
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro π _
      rw [map_prod]
      refine Finset.prod_congr rfl ?_
      intro c _
      rw [MvPolynomial.map_X]
    dsimp only [Q_B]
    rw [map_add, hperm_map, map_mul, MvPolynomial.map_C, map_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro σ _
    have hL :
        MvPolynomial.C (algebraMap K[X] (RatFunc K) Polynomial.X) *
          (MvPolynomial.map (algebraMap K[X] (RatFunc K)))
            (MvPolynomial.C (Polynomial.C ((curveAParity σ : K) * invG)) * R σ) =
        MvPolynomial.C (algebraMap K[X] (RatFunc K) Polynomial.X *
            algebraMap K[X] (RatFunc K) (Polynomial.C ((curveAParity σ : K) * invG))) *
          (MvPolynomial.map (algebraMap K[X] (RatFunc K))) (R σ) := by
      rw [map_mul, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
    have hR2 :
        MvPolynomial.C (curveAWeight K n σ) *
          (MvPolynomial.map (algebraMap K[X] (RatFunc K)))
            (MvPolynomial.C (Polynomial.X ^ glynnG n) * R σ) =
        MvPolynomial.C (curveAWeight K n σ *
            algebraMap K[X] (RatFunc K) (Polynomial.X ^ glynnG n)) *
          (MvPolynomial.map (algebraMap K[X] (RatFunc K))) (R σ) := by
      rw [map_mul, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
    rw [hL, hR2]
    congr 2
    rw [hpowG]
    have hmapX : algebraMap K[X] (RatFunc K) (Polynomial.X * Polynomial.X ^ (glynnG n - 1)) =
        algebraMap K[X] (RatFunc K) Polynomial.X *
          algebraMap K[X] (RatFunc K) (Polynomial.X ^ (glynnG n - 1)) := map_mul _ _ _
    rw [hmapX]
    unfold curveAWeight
    have hcast_inv :
        algebraMap K[X] (RatFunc K) (Polynomial.C ((curveAParity σ : K) * invG)) =
          (curveAParity σ : RatFunc K) * ((glynnG n : RatFunc K))⁻¹ := by
      change algebraMap K[X] (RatFunc K) (algebraMap K K[X] ((curveAParity σ : K) * invG)) = _
      rw [← IsScalarTower.algebraMap_apply K K[X] (RatFunc K), map_mul]
      simp only [invG, map_intCast, map_inv₀, map_natCast]
    rw [hcast_inv]
    field_simp [hXne]
  · dsimp only [Q_B, evalZeroPoly]
    rw [map_add, map_mul, MvPolynomial.map_C]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero, zero_mul, add_zero]
    unfold permPoly
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro π _
    rw [map_prod]
    refine Finset.prod_congr rfl ?_
    intro c _
    rw [MvPolynomial.map_X]

end PermPaper4Barriers.Curve
end
