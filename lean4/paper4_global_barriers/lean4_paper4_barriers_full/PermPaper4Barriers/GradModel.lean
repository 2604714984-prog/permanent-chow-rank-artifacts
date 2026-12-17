module
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Tactic.Linarith
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring

public import Mathlib.Algebra.CharZero.Infinite

public import Mathlib.Algebra.MvPolynomial.CommRing

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/- The multigraded argument adapts D1ExponentialBarrier, ParentBlocks,
   ChowCone and GradientModel in the frozen X3/X4 development.
   The cutoff is now arbitrary, including throughout the nonlinear argument. -/
open Finset MvPolynomial Module
noncomputable section
namespace PermPaper4Barriers.Grad
@[expose] public section

section CoefficientSystem

variable {K ι σ : Type} [Field K] [DecidableEq ι] [Fintype ι] {B : ℕ}

def Faithful (B : ℕ) (T : Set (σ → K)) : Prop :=
  ∀ (f : MvPolynomial σ K) (d : ℕ), d ≤ B → f.IsHomogeneous d →
    (∀ y ∈ T, eval y f = 0) → f = 0

def expand (x : ι → σ → K) : MvPolynomial (ι × σ) K →ₐ[K] MvPolynomial ι K :=
  aeval fun ij => C (x ij.1 ij.2) * X ij.1

def Slice (d : ℕ) (g : (σ → K) → K) : Prop :=
  ∃ p : MvPolynomial σ K, p.IsHomogeneous d ∧ ∀ y, g y = eval y p

theorem slice_sum {α : Type} (s : Finset α) {d : ℕ} (f : α → (σ → K) → K)
    (h : ∀ i ∈ s, Slice d (f i)) : Slice d (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, isHomogeneous_zero .., by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p, hp, ep⟩ := h i (mem_insert_self ..)
    obtain ⟨q, hq, eq⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    exact ⟨p + q, hp.add hq, by intro y; dsimp only at *; rw [sum_insert hi, map_add, ep, eq]⟩

omit [Fintype ι] in
theorem slice_coeff (x : ι → σ → K) (i : ι) (p : MvPolynomial (ι × σ) K) (a : ι →₀ ℕ) :
    Slice (a i) (fun y => (expand (Function.update x i y) p).coeff a) := by
  induction p using MvPolynomial.induction_on generalizing a with
  | C c =>
    by_cases h : 0 = a
    · subst a
      exact ⟨C c, isHomogeneous_C .., by simp [expand, algebraMap_eq, coeff_C]⟩
    exact ⟨0, isHomogeneous_zero .., by simp [expand, algebraMap_eq, coeff_C, h]⟩
  | add p q hp hq =>
    obtain ⟨f,hf,ef⟩ := hp a
    obtain ⟨g,hg,eg⟩ := hq a
    exact ⟨f + g, hf.add hg, by intro y; dsimp only at *; simp [ef, eg]⟩
  | mul_X p ij hp =>
    simp only [map_mul, coeff_mul]
    apply slice_sum
    intro b hb
    have hab := mem_antidiagonal.mp hb
    obtain ⟨f,hf,ef⟩ := hp b.1
    have de : a i = b.1 i + b.2 i := by rw [← hab]; rfl
    rw [de]
    by_cases h : Finsupp.single ij.1 1 = b.2
    · rw [← h, Finsupp.single_apply]
      by_cases e : ij.1 = i
      · rw [ite_eq_left e]
        refine ⟨f * X ij.2, hf.mul (isHomogeneous_X ..), ?_⟩
        intro y
        dsimp only at ef ⊢
        rw [ef, map_mul, eval_X]
        simp [expand, coeff_C_mul, coeff_X, e]
      · rw [ite_eq_right e]
        refine ⟨f * C (x ij.1 ij.2), hf.mul (isHomogeneous_C ..), ?_⟩
        intro y
        dsimp only at ef ⊢
        rw [ef, map_mul, eval_C]
        simp [expand, coeff_C_mul, coeff_X, Function.update_of_ne e]
    exact ⟨0, isHomogeneous_zero .., by simp [expand, coeff_C_mul, coeff_X, h]⟩

omit [DecidableEq ι] [Fintype ι] in
theorem expand_eval (x : ι → σ → K) (z : ι → K) (p : MvPolynomial (ι × σ) K) :
    eval z (expand x p) = eval (fun ij => x ij.1 ij.2 * z ij.1) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [expand, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p ij hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [expand]

theorem transport [Infinite K] {T : Set (σ → K)} (hc : Faithful B T)
    (hs : ∀ y ∈ T, ∀ t : K, (fun j => y j * t) ∈ T)
    (p : MvPolynomial (ι × σ) K) (hz : ∀ x : ι → σ → K, (∀ i, x i ∈ T) →
      eval (fun ij => x ij.1 ij.2) p = 0)
    (a : ι →₀ ℕ) (ha : ∀ i, a i ≤ B) (x : ι → σ → K) :
    (expand x p).coeff a = 0 := by
  suffices h : ∀ s : Finset ι, ∀ u : ι → σ → K, (∀ j ∉ s, u j ∈ T) →
      (expand u p).coeff a = 0 from h univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u hu
    have h : expand u p = 0 := by
      apply MvPolynomial.funext
      intro z
      rw [expand_eval, map_zero]
      exact hz (fun i j => u i j * z i) (fun i => hs _ (hu i (by simp)) _)
    simp [h]
  | @insert i s _ ih =>
    intro u hu
    obtain ⟨f,hf,ef⟩ := slice_coeff u i p a
    dsimp only at ef
    have h : f = 0 := by
      apply hc f _ (ha i) hf
      intro y hy
      rw [← ef]
      apply ih
      intro j hj
      by_cases e : j = i
      · simpa [e] using hy
      rw [Function.update_of_ne e]
      exact hu j (by simp [e,hj])
    simpa [h] using ef (u i)

def Truncated (B : ℕ) (p : MvPolynomial ι K) : Prop := ∀ a : ι →₀ ℕ, (∀ i, a i ≤ B) → p.coeff a = 0

omit [Fintype ι] in
theorem trunc_mul {p : MvPolynomial ι K} (hp : Truncated B p) (q : MvPolynomial ι K) :
    Truncated B (p * q) := by
  intro a ha
  rw [coeff_mul]
  apply sum_eq_zero
  intro b hb
  have h : b.1 + b.2 = a := mem_antidiagonal.mp hb
  rw [hp _ (fun i => le_trans (Nat.le_add_right _ (b.2 i)) (by
    simpa only [← h, Finsupp.add_apply] using ha i)), zero_mul]

def linearSum (ι K : Type) [Fintype ι] [Field K] : MvPolynomial ι K := ∑ i, X i

omit [DecidableEq ι] in
theorem mass_bound (a : ι →₀ ℕ) (ha : ∀ i, a i ≤ B) :
    a.sum (fun _ m => m) ≤ B * Fintype.card ι := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => ha i)

theorem inversion (q : MvPolynomial ι K)
    (h : Truncated B (q * (linearSum ι K - 1) - 1))
    (a : ι →₀ ℕ) (ha : ∀ i, a i ≤ B) :
    q.coeff a = -(a.multinomial : K) := by
  let N := B * Fintype.card ι + 1
  let S := linearSum ι K
  let G := ∑ j ∈ range N, S ^ j
  have he : (q * (S - 1) - 1) * G = S ^ N * q - q - G := by
    rw [sub_mul, mul_assoc, mul_comm (S - 1), geom_sum_mul, mul_sub, one_mul, mul_one, mul_comm]
  have ht := trunc_mul h G
  rw [he] at ht
  have hz : Truncated B (S ^ N) := by
    intro b hb
    have hb' : b.sum (fun _ m => m) < N := Nat.lt_succ_of_le (mass_bound b hb)
    simp [S,linearSum,coeff_sum_X_pow_of_fintype, hb'.ne]
  have hg : G.coeff a = (a.multinomial : K) := by
    have ha' : a.sum (fun _ m => m) < N := Nat.lt_succ_of_le (mass_bound a ha)
    simp [G,S,linearSum,coeff_sum_X_pow_of_fintype,ha']
  have hc := ht a ha
  simp [trunc_mul hz q a ha, hg] at hc
  exact neg_injective (by simpa using sub_eq_zero.mp hc)

omit [DecidableEq ι] in
theorem multinomial_formula [CharZero K] (a : ι →₀ ℕ) :
    (a.multinomial : K) = ((∑ i, a i).factorial : K) / ∏ i, ((a i).factorial : K) ∧
    (a.multinomial : K) ≠ 0 := by
  rw [Finsupp.multinomial_eq_of_support_subset (subset_univ _)]
  constructor
  · rw [eq_div_iff (prod_ne_zero_iff.mpr (fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
      mul_comm]
    exact_mod_cast Nat.multinomial_spec univ a
  exact Nat.cast_ne_zero.mpr (Nat.multinomial_pos ..).ne'

omit [DecidableEq ι] [Fintype ι] in
theorem degree_expand (x : ι → σ → K) (p : MvPolynomial (ι × σ) K) :
    (expand x p).totalDegree ≤ p.totalDegree := by
  change (eval₂ C (fun ij => C (x ij.1 ij.2) * X ij.1) p).totalDegree ≤ _
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro a ha
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans (le_trans ?_ (le_totalDegree ha))
  apply sum_le_sum
  intro i _
  refine (totalDegree_pow ..).trans ?_
  refine le_trans (Nat.mul_le_mul_left _ (totalDegree_mul ..)) ?_
  simp

def residual (ι : Type) [Fintype ι] (P : σ → K) (j : σ) : MvPolynomial (ι × σ) K :=
  (∑ i : ι, X (i,j)) - C (P j)

omit [DecidableEq ι] in
theorem expand_residual (P : σ → K) (j : σ) :
    expand (fun _ : ι => P) (residual ι P j) = C (P j) * (linearSum ι K - 1) := by
  simp [expand,residual,linearSum,algebraMap_eq,mul_sub,mul_sum]

variable [Fintype σ] [CharZero K] {T : Set (σ → K)}
    (hc : Faithful B T) (hs : ∀ y ∈ T, ∀ t : K, (fun j => y j * t) ∈ T)

def paired (P : σ → K) (Q : σ → MvPolynomial (ι × σ) K) : MvPolynomial ι K :=
  ∑ j, expand (fun _ => P) (Q j) * C (P j)

def IdentityOn (T : Set (σ → K)) (p : MvPolynomial (ι × σ) K) : Prop :=
  ∀ x : ι → σ → K, (∀ i, x i ∈ T) → eval (fun ij => x ij.1 ij.2) p = 1

include hc hs in
theorem all_blocks (P : σ → K) (Q : σ → MvPolynomial (ι × σ) K)
    (he : IdentityOn T (∑ j, Q j * residual ι P j)) (a : ι →₀ ℕ) (ha : ∀ i, a i ≤ B) :
    (paired P Q).coeff a = -(((∑ i, a i).factorial : K) / ∏ i, ((a i).factorial : K)) ∧
    (paired P Q).coeff a ≠ 0 := by
  have h : Truncated B (paired P Q * (linearSum ι K - 1) - 1) := by
    intro b hb
    have z := transport hc hs ((∑ j, Q j * residual ι P j) - 1)
      (fun x hx => by rw [map_sub, he x hx, map_one, sub_self]) b hb (fun _ => P)
    simpa only [map_sub,map_one,map_sum,map_mul,expand_residual,paired,sum_mul,mul_assoc] using z
  rw [inversion _ h a ha]
  exact ⟨congrArg Neg.neg (multinomial_formula (K := K) a).1,
    neg_ne_zero.mpr (multinomial_formula a).2⟩

def boxIndex (B : ℕ) (u : ι → Fin (B + 1)) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (u i).val)

include hc hs in
theorem exponential_barrier (P : σ → K) (Q : σ → MvPolynomial (ι × σ) K)
    (he : IdentityOn T (∑ j, Q j * residual ι P j)) :
    (B + 1) ^ Fintype.card ι ≤ (paired P Q).support.card ∧
    B * Fintype.card ι ≤ univ.sup (fun j => (Q j).totalDegree) := by
  have h (u : ι → Fin (B + 1)) : boxIndex B u ∈ (paired P Q).support :=
    mem_support_iff.mpr (all_blocks hc hs P Q he _ (fun i => Nat.le_of_lt_succ (u i).isLt)).2
  constructor
  · have hi : Function.Injective (boxIndex B (ι := ι)) := by
      intro u v huv
      funext i
      exact Fin.ext (congrArg (fun f : ι →₀ ℕ => f i) huv)
    simpa using card_le_card_of_injOn (boxIndex B) (s := univ) (t := (paired P Q).support)
      (fun u _ => h u) hi.injOn
  have ht := le_totalDegree (h (fun _ => ⟨B, Nat.lt_succ_self B⟩))
  rw [Finsupp.sum_fintype _ _ (by simp)] at ht
  change (∑ _ : ι, (B : ℕ)) ≤ _ at ht
  simp only [sum_const,card_univ,smul_eq_mul] at ht
  rw [mul_comm]
  refine ht.trans (totalDegree_finsetSum_le ?_)
  intro j hj
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,add_zero]
  exact (degree_expand ..).trans (le_sup (f := fun j => (Q j).totalDegree) hj)

def residualRead (ι : Type) [Fintype ι] (P l : σ → K) : MvPolynomial (ι × σ) K :=
  ∑ j, C (l j) * residual ι P j

omit [DecidableEq ι] [CharZero K] in
theorem read_diag (P l : σ → K) :
    expand (fun _ : ι => P) (residualRead ι P l) =
      C (∑ j, l j * P j) * (linearSum ι K - 1) := by
  simp only [residualRead,map_sum,map_mul,expand_residual,sum_mul,mul_assoc]
  simp [expand,algebraMap_eq]

omit [DecidableEq ι] [CharZero K] in
theorem sum_degree : (linearSum ι K - 1).totalDegree ≤ 1 := by
  apply (totalDegree_sub ..).trans
  exact max_le (totalDegree_finsetSum_le fun i _ => by simp) (by simp)

omit [CharZero K] in
theorem missing_top (a : ι →₀ ℕ) (c : K) (d : ℕ)
    (hb : d + 1 + ∑ i, min (a i) B ≤ B * Fintype.card ι) :
    (monomial a c * (linearSum ι K - 1) ^ d).coeff (boxIndex B (fun _ => ⟨B, Nat.lt_succ_self B⟩)) = 0 := by
  by_cases h : ∀ i, a i ≤ B
  · simp only [min_eq_left (h _)] at hb
    by_contra hz
    have htop := (le_totalDegree (mem_support_iff.mpr hz)).trans
      ((totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_monomial_le ..)
        ((totalDegree_pow ..).trans (Nat.mul_le_mul_left d sum_degree))))
    rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype a _ (by simp)] at htop
    change (∑ _ : ι, (B : ℕ)) ≤ (∑ i, a i) + d * 1 at htop
    simp only [sum_const,card_univ,smul_eq_mul, mul_one] at htop
    rw [mul_comm (Fintype.card ι)] at htop
    omega
  have ht : Truncated B (monomial a c) := by
    intro b hb'
    exact (coeff_monomial b a c).trans (ite_eq_right (by rintro rfl; contradiction))
  exact trunc_mul ht _ _ (fun _ => le_rfl)

include hc hs in
theorem nonlinear_exclusion {τ : Type} [Fintype τ] (P : σ → K)
    (H : τ → MvPolynomial (ι × σ) K) (a : τ → ι →₀ ℕ) (d : τ → ℕ)
    (l : ∀ t, Fin (d t + 1) → σ → K)
    (hom : ∀ t x, ∃ c, expand x (H t) = monomial (a t) c)
    (hb : ∀ t, d t + 1 + ∑ i, min (a t i) B ≤ B * Fintype.card ι) :
    ¬ IdentityOn T (∑ t, H t * ∏ j, residualRead ι P (l t j)) := by
  intro he
  let x : ι → σ → K := fun _ => P
  let p := ∑ t, H t * ∏ j, residualRead ι P (l t j)
  choose c hc' using fun t => hom t x
  let b (t : τ) := c t * ∏ j, ∑ i, l t j i * P i
  let q := ∑ t, monomial (a t) (b t) * (linearSum ι K - 1) ^ d t
  have hx : expand x p = q * (linearSum ι K - 1) := by
    simp only [p,q,map_sum,map_mul,map_prod,hc',sum_mul]
    apply sum_congr rfl
    intro t _
    simp only [x,read_diag,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← map_prod,
      pow_succ,b,← mul_assoc]
    rw [mul_comm (monomial _ _), C_mul_monomial, mul_comm (c t)]
  have ht : Truncated B (q * (linearSum ι K - 1) - 1) := by
    rw [← hx, ← map_one (expand x), ← map_sub]
    exact fun u hu => transport hc hs _ (fun y hy => by rw [map_sub, he y hy, map_one, sub_self]) u hu x
  have hz := inversion _ ht (boxIndex B (fun _ => ⟨B, Nat.lt_succ_self B⟩)) (fun _ => le_rfl)
  have hu : q.coeff (boxIndex B (fun _ => ⟨B, Nat.lt_succ_self B⟩)) = 0 := by
    unfold q
    rw [coeff_sum]
    exact sum_eq_zero fun t _ => missing_top _ _ _ (hb t)
  exact neg_ne_zero.mpr (multinomial_formula _).2 (hz.symm.trans hu)

omit [DecidableEq ι] [Fintype ι] [Fintype σ] in
theorem open_identity {X : Type} (z : X → MvPolynomial σ K) (g : MvPolynomial σ K)
    (hg : g ≠ 0) (p : MvPolynomial X K)
    (hp : ∀ u, eval u g ≠ 0 → eval (fun i => eval u (z i)) p = 1) :
    ∀ u, eval (fun i => eval u (z i)) p = 1 := by
  have h : g * (aeval z p - 1) = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [map_mul,map_sub,map_one,map_zero]
    by_cases he : eval u g = 0
    · rw [he,zero_mul]
    apply mul_eq_zero.mpr
    right
    apply sub_eq_zero.mpr
    change aeval u (aeval z p) = 1
    rw [comp_aeval_apply]
    exact hp _ he
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hg)
  intro u
  change aeval (fun i => aeval u (z i)) p = 1
  rw [← comp_aeval_apply,he,map_one]

omit [DecidableEq ι] [Fintype ι] [Fintype σ] in
theorem extend_from_slots {X : Type} (z : ι × σ → MvPolynomial X K) (g : MvPolynomial X K)
    (hg : g ≠ 0) (p : MvPolynomial (ι × σ) K)
    (onto : ∀ x : ι → σ → K, (∀ i, x i ∈ T) →
      ∃ u : X → K, ∀ ij : ι × σ, eval u (z ij) = x ij.1 ij.2)
    (hp : ∀ u, eval u g ≠ 0 → eval (fun ij => eval u (z ij)) p = 1) : IdentityOn T p := by
  intro x hx
  obtain ⟨u,hu⟩ := onto x hx
  simpa only [hu] using open_identity z g hg p hp u

omit [DecidableEq ι] [Fintype ι] [CharZero K] in
theorem paired_blocks (P : σ → K) (Q : σ → MvPolynomial (ι × σ) K) (a : ι →₀ ℕ) :
    (paired P Q).coeff a = ∑ j, (expand (fun _ => P) (Q j)).coeff a * P j := by
  unfold paired
  rw [coeff_sum]
  exact sum_congr rfl fun j _ => by rw [mul_comm,coeff_C_mul,mul_comm]

def diagonalSupport (P : σ → K) (Q : σ → MvPolynomial (ι × σ) K) :=
  univ.biUnion fun j => (expand (fun _ => P) (Q j)).support

include hc hs in
theorem vector_support (P : σ → K) (Q : σ → MvPolynomial (ι × σ) K)
    (he : IdentityOn T (∑ j, Q j * residual ι P j)) :
    (B + 1) ^ Fintype.card ι ≤ (diagonalSupport P Q).card ∧
      boxIndex B (fun _ => ⟨B, Nat.lt_succ_self B⟩) ∈ diagonalSupport P Q ∧
      ∀ a : ι →₀ ℕ, (∀ i, a i ≤ B) → ∃ j, (expand (fun _ => P) (Q j)).coeff a ≠ 0 := by
  have hsub : (paired P Q).support ⊆ diagonalSupport P Q := by
    intro a ha
    rw [mem_support_iff,paired_blocks] at ha
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero ha
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_support_iff.mpr (left_ne_zero_of_mul hj)⟩
  have hm (a : ι →₀ ℕ) (ha : ∀ i, a i ≤ B) :=
    hsub (mem_support_iff.mpr (all_blocks hc hs P Q he a ha).2)
  refine ⟨(exponential_barrier hc hs P Q he).1.trans (card_le_card hsub),
    hm _ (fun _ => le_rfl),fun a ha => ?_⟩
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (hm a ha)
  exact ⟨j,mem_support_iff.mp hj⟩

def graded : MvPolynomial (ι × σ) K →+* MvPolynomial ι (MvPolynomial (ι × σ) K) :=
  eval₂Hom (C.comp C) fun ij => C (X ij) * X ij.1

def block (p : MvPolynomial (ι × σ) K) (a : ι →₀ ℕ) : MvPolynomial (ι × σ) K :=
  (graded p).coeff a

omit [DecidableEq ι] [Fintype ι] [Fintype σ] [CharZero K] in
theorem reassemble (p : MvPolynomial (ι × σ) K) :
    ∑ a ∈ (graded p).support, block p a = p := by
  have h : eval (fun _ => 1) (graded p) = p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [graded]
    | add p q hp hq => rw [map_add,map_add,hp,hq]
    | mul_X p ij hp =>
      rw [map_mul,map_mul,hp]
      simp [graded]
  simpa [eval_eq,block] using h

omit [DecidableEq ι] [Fintype ι] [Fintype σ] [CharZero K] in
theorem block_eval (p : MvPolynomial (ι × σ) K) (x : ι → σ → K) (a : ι →₀ ℕ) :
    eval (fun ij => x ij.1 ij.2) (block p a) = (expand x p).coeff a := by
  have h : MvPolynomial.map (eval (fun ij : ι × σ => x ij.1 ij.2)) (graded p) = expand x p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [graded,expand,algebraMap_eq]
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X p ij hp =>
      rw [map_mul,map_mul,map_mul,hp]
      simp [graded,expand]
  rw [block,← coeff_map,h]

omit [DecidableEq ι] [Fintype ι] [Fintype σ] [CharZero K] in
theorem homogeneous (p : MvPolynomial (ι × σ) K) (x : ι → σ → K) (a : ι →₀ ℕ) :
    expand x (block p a) = monomial a ((expand x p).coeff a) := by
  classical
  induction p using MvPolynomial.induction_on generalizing a with
  | C c =>
    by_cases h : 0 = a
    · subst a
      simp [expand,block,graded,algebraMap_eq,← C_apply]
    simp [expand,block,graded,algebraMap_eq,coeff_C,h]
  | add p q hp hq =>
    rw [show block (p+q) a = block p a + block q a by simp [block],map_add,hp,hq,
      map_add]
    simp
  | mul_X p ij hp =>
    let b := a - Finsupp.single ij.1 1
    have e₁ : block (p * X ij) a =
        if ij.1 ∈ a.support then X ij * block p b else 0 := by
      simp only [block, map_mul, show graded (X ij : MvPolynomial (ι × σ) K) =
        C (X ij) * X ij.1 by simp [graded],← mul_assoc,coeff_mul_X',b]
      rw [mul_comm _ (C _),coeff_C_mul]
    have e₂ : (expand x (p * X ij)).coeff a =
        if ij.1 ∈ a.support then x ij.1 ij.2 * (expand x p).coeff b else 0 := by
      rw [map_mul, show expand x (X ij) = C (x ij.1 ij.2) * X ij.1 by simp [expand],
        ← mul_assoc,coeff_mul_X',mul_comm _ (C _),coeff_C_mul]
    rw [e₁,e₂]
    by_cases h : ij.1 ∈ a.support
    · have hs : Finsupp.single ij.1 1 ≤ a := Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h))
      have hb : b + Finsupp.single ij.1 1 = a := tsub_add_cancel_of_le hs
      rw [ite_eq_left h,ite_eq_left h,map_mul,hp,
        show expand x (X ij) = C (x ij.1 ij.2) * X ij.1 by simp [expand],
        mul_comm _ (monomial _ _),← mul_assoc, mul_comm _ (C _),C_mul_monomial]
      rw [← hb,monomial_add_single,pow_one]
    simp [h]


omit [CharZero K] in
theorem recurrence (q : MvPolynomial ι K)
    (h : Truncated B (q * (linearSum ι K - 1) - 1)) (a : ι →₀ ℕ) (ha : ∀ i, a i ≤ B) :
    q.coeff a = (∑ i ∈ a.support, q.coeff (a - Finsupp.single i 1)) -
      (if 0 = a then 1 else 0) := by
  have he := h a ha
  rw [linearSum,mul_sub,mul_one,mul_sum,coeff_sub,coeff_sub,coeff_sum,coeff_one] at he
  simp only [coeff_mul_X',← sum_filter,filter_mem_eq_inter,univ_inter] at he
  exact (eq_sub_iff_add_eq.mpr (add_comm _ _ |>.trans (sub_eq_iff_eq_add.mp (sub_eq_zero.mp he)).symm))

variable
    (hc : Faithful B T) (hs : ∀ y ∈ T, ∀ t : K, (fun j => y j * t) ∈ T)
    (P : σ → K) (Q : σ → MvPolynomial (ι × σ) K)
    (he : IdentityOn T (∑ j, Q j * residual ι P j))

def supportSet (Q : σ → MvPolynomial (ι × σ) K) :=
  univ.biUnion fun j => (graded (Q j)).support

include hc hs he in
theorem diagonal_recurrence (a : ι →₀ ℕ) (ha : ∀ i, a i ≤ B) :
    (paired P Q).coeff a =
      (∑ i ∈ a.support, (paired P Q).coeff (a - Finsupp.single i 1)) -
      (if 0 = a then 1 else 0) := by
  apply recurrence _ _ a ha
  intro b hb
  have z := transport hc hs ((∑ j, Q j * residual ι P j) - 1)
    (fun x hx => by rw [map_sub, he x hx, map_one, sub_self]) b hb (fun _ => P)
  simpa only [map_sub,map_one,map_sum,map_mul,expand_residual,paired,sum_mul,mul_assoc] using z

include hc hs he in
theorem actual_blocks :
    (∀ a : ι →₀ ℕ, (∀ i, a i ≤ B) →
      (∑ j, eval (fun ij : ι × σ => P ij.2) (block (Q j) a) * P j) =
        -(((∑ i, a i).factorial : K) / ∏ i, ((a i).factorial : K)) ∧
      ∃ j, block (Q j) a ≠ 0) ∧
    boxIndex B (fun _ => ⟨B, Nat.lt_succ_self B⟩) ∈ supportSet Q ∧ (B + 1) ^ Fintype.card ι ≤ (supportSet Q).card ∧
    B * Fintype.card ι ≤ univ.sup (fun j => (Q j).totalDegree) := by
  obtain ⟨hsz,htop,hall⟩ := vector_support hc hs P Q he
  have hn (a : ι →₀ ℕ) (j : σ)
      (hj : (expand (fun _ => P) (Q j)).coeff a ≠ 0) : block (Q j) a ≠ 0 := by
    rw [← block_eval] at hj
    exact fun h => hj (by rw [h,map_zero])
  have hsub : diagonalSupport P Q ⊆ supportSet Q := by
    intro a ha
    obtain ⟨j,hj,hja⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨j,hj,mem_support_iff.mpr (hn _ _ (mem_support_iff.mp hja))⟩
  refine ⟨fun a ha => ?_,hsub htop,hsz.trans (card_le_card hsub),
    (exponential_barrier hc hs P Q he).2⟩
  obtain ⟨j,hj⟩ := hall a ha
  refine ⟨?_,j,hn a j hj⟩
  rw [← (all_blocks hc hs P Q he a ha).1,paired_blocks]
  exact sum_congr rfl (fun j _ =>
    congrArg (· * P j) (block_eval _ (fun _ => P) _))
end CoefficientSystem

section FormsAndGradients

abbrev Forms (I K : Type) [Field K] (D : ℕ) := ↥(homogeneousSubmodule I K D)

theorem forms_finite (I K : Type) [Fintype I] [Field K] (D : ℕ) :
    Module.Finite K (Forms I K D) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)

variable {I K σ ι : Type} [Field K] [Fintype I] {n B : ℕ}

def linear (v : I → K) : MvPolynomial I K := ∑ i, C (v i) * X i

theorem linear_degree (v : I → K) : (linear v).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun i _ => (isHomogeneous_X K i).C_mul _)

theorem linear_eval (v x : I → K) : eval x (linear v) = x ⬝ᵥ v := by
  simp [linear,dotProduct,mul_comm]

def splitForm (z : Fin n × I → K) : Forms I K n :=
  ⟨∏ j : Fin n, linear (fun i => z (j,i)), by
    rw [mem_homogeneousSubmodule]
    simpa using IsHomogeneous.prod (univ : Finset (Fin n))
      (fun j => linear (fun i => z (j,i))) (fun _ => 1) (fun j _ => linear_degree _)⟩

variable [CharZero K]

def point (x : I → K) : Module.Dual K (Forms I K n) :=
  (aeval x).toLinearMap.comp (homogeneousSubmodule I K n).subtype

attribute [local instance] forms_finite

theorem point_span (l : Module.Dual K (Forms I K n)) :
    l ∈ Submodule.span K (Set.range point) := by
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  intro f hf
  have h : f = 0 := by
    apply Subtype.ext
    apply MvPolynomial.funext
    intro x
    change eval x f.val = eval x 0
    rw [map_zero]
    exact (iInf_le (fun z : I → K => LinearMap.ker (point z : Module.Dual K (Forms I K n))) x) hf
  rw [h]
  exact Submodule.zero_mem _

theorem slots_parametric :
    ∀ l : Module.Dual K (Forms I K n), ∃ p : MvPolynomial (Fin n × I) K, ∀ z, eval z p = l (splitForm z) := by
  intro l
  induction point_span l using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨x,rfl⟩ := hl
    refine ⟨∏ j : Fin n, ∑ i, C (x i) * X (j,i),fun z => ?_⟩
    change _ = eval x (∏ j : Fin n, linear (fun i => z (j,i)))
    simp [linear_eval,dotProduct]
  | zero => exact ⟨0,by simp⟩
  | add l m _ _ hl hm =>
    obtain ⟨p,ep⟩ := hl
    obtain ⟨q,eq⟩ := hm
    exact ⟨p+q,by simp [ep,eq]⟩
  | smul t l _ hl =>
    obtain ⟨p,ep⟩ := hl
    exact ⟨C t * p,by simp [ep]⟩

end FormsAndGradients

variable {I K σ ι : Type} [Field K] [Fintype I] {n B : ℕ}

def gradient (I K : Type) [Field K] (n : ℕ) :
    Forms I K n →ₗ[K] (I → MvPolynomial I K) :=
  LinearMap.pi fun i => (pderiv i).toLinearMap.comp (homogeneousSubmodule I K n).subtype

theorem faithful [CharZero K] (hn : 0 < n) : Function.Injective (gradient I K n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have hz (i : I) : pderiv i f.val = 0 := congrFun hf i
  have hd : f.val.IsHomogeneous n := f.property
  have he := hd.sum_X_mul_pderiv
  simp only [hz,mul_zero,sum_const_zero,nsmul_eq_mul] at he
  exact Subtype.ext ((mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hn.ne'))

theorem read_linear (v : I → K) (i : I) : pderiv i (linear v) = C (v i) := by
  classical
  simp [linear,map_sum,pderiv_X,Pi.single_apply, mul_ite]

omit [Fintype I] in
theorem read_product (i : I) (s : Finset (Fin n)) (f : Fin n → MvPolynomial I K) :
    pderiv i (∏ j ∈ s, f j) = ∑ j ∈ s, pderiv i (f j) * ∏ k ∈ s.erase j, f k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,pderiv_mul,ih,sum_insert ha,erase_insert ha,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hn : j ≠ a := by rintro rfl; contradiction
    rw [erase_insert_of_ne (Ne.symm hn),prod_insert (by simp [ha])]
    ring

theorem physical_derivative (z : Fin n × I → K) (i : I) :
    gradient I K n (splitForm z) i =
      ∑ j : Fin n, C (z (j,i)) * ∏ k ∈ univ.erase j, linear (fun t => z (k,t)) := by
  change pderiv i (∏ j : Fin n, linear (fun t => z (j,t))) = _
  simp only [read_product,read_linear]

theorem absorb (hn : 0 < n) (z : Fin n × I → K) (t : K) :
    t • splitForm z ∈ Set.range splitForm := by
  let a : Fin n := ⟨0,hn⟩
  let y : Fin n × I → K := fun ji => if ji.1 = a then t * z ji else z ji
  refine ⟨y,?_⟩
  apply Subtype.ext
  change (∏ j : Fin n, linear (fun i => y (j,i))) =
    t • (∏ j : Fin n, linear (fun i => z (j,i)))
  rw [← mul_prod_erase _ _ (mem_univ a),smul_eq_C_mul,
    ← mul_prod_erase _ (fun j => linear (fun i => z (j,i))) (mem_univ a),← mul_assoc]
  congr 1
  · simp [linear,y,map_mul,mul_sum,mul_assoc]
  apply prod_congr rfl
  intro j hj
  simp [y,(mem_erase.mp hj).1]

variable [CharZero K] (e : LinearMap.range (gradient I K n) ≃ₗ[K] (σ → K))

def coords := e.toLinearMap.comp (gradient I K n).rangeRestrict

def node (z : Fin n × I → K) := coords e (splitForm z)

omit [CharZero K] in
theorem cone (hn : 0 < n) (x : σ → K) (hx : x ∈ Set.range (node e)) (t : K) :
    (fun j => x j * t) ∈ Set.range (node e) := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨y,hy⟩ := absorb hn z t
  refine ⟨y,?_⟩
  unfold node
  rw [hy,map_smul]
  funext j
  simp [mul_comm]

def slotPoly (j : σ) : MvPolynomial (Fin n × I) K :=
  (slots_parametric ((LinearMap.proj j).comp (coords e))).choose

theorem slot_eval (j : σ) (z : Fin n × I → K) : eval z (slotPoly e j) = node e z j :=
  (slots_parametric ((LinearMap.proj j).comp (coords e))).choose_spec z

def allSlots (ij : ι × σ) : MvPolynomial (ι × Fin n × I) K :=
  rename (fun k => (ij.1,k)) (slotPoly e ij.2)

theorem slot_surjection (x : ι → σ → K) (hx : ∀ i, x i ∈ Set.range (node e)) :
    ∃ u, ∀ ij : ι × σ, eval u (allSlots e ij) = x ij.1 ij.2 := by
  choose z hz using hx
  refine ⟨fun p => z p.1 p.2, fun ij => ?_⟩
  rw [allSlots,eval_rename,slot_eval]
  exact congrFun (hz ij.1) ij.2

variable [DecidableEq ι] [Fintype ι] [Fintype σ]

theorem open_gradient_barrier (hn : 2 ≤ n) (hc : Faithful B (Set.range (node e)))
    (P : Forms I K n) (Q : σ → MvPolynomial (ι × σ) K)
    (g : MvPolynomial (ι × Fin n × I) K) (hg : g ≠ 0)
    (he : ∀ u, eval u g ≠ 0 → eval (fun ij => eval u (allSlots e ij))
      (∑ j, Q j * residual ι (coords e P) j) = 1) :
    (∀ a : ι →₀ ℕ, (∀ i, a i ≤ B) →
      (paired (coords e P) Q).coeff a = -(((∑ i, a i).factorial : K) /
        ∏ i, ((a i).factorial : K)) ∧ (paired (coords e P) Q).coeff a ≠ 0) ∧
    (B + 1) ^ Fintype.card ι ≤ (diagonalSupport (coords e P) Q).card ∧
    B * Fintype.card ι ≤ univ.sup (fun j => (Q j).totalDegree) := by
  have h := extend_from_slots (allSlots e) g hg _ (slot_surjection e) he
  have hs := cone e (by omega : 0 < n)
  exact ⟨all_blocks hc hs _ Q h,(vector_support hc hs _ Q h).1,
    (exponential_barrier hc hs _ Q h).2⟩

theorem open_actual_blocks (hn : 2 ≤ n) (hc : Faithful B (Set.range (node e)))
    (P : Forms I K n) (Q : σ → MvPolynomial (ι × σ) K)
    (g : MvPolynomial (ι × Fin n × I) K) (hg : g ≠ 0)
    (he : ∀ u, eval u g ≠ 0 → eval (fun ij => eval u (allSlots e ij))
      (∑ j, Q j * residual ι (coords e P) j) = 1) :
    (∀ a : ι →₀ ℕ, (∀ i, a i ≤ B) →
      (∑ j, eval (fun ij : ι × σ => coords e P ij.2) (block (Q j) a) * coords e P j) =
        -(((∑ i, a i).factorial : K) / ∏ i, ((a i).factorial : K)) ∧
      ∃ j, block (Q j) a ≠ 0) ∧
    boxIndex B (fun _ => ⟨B, Nat.lt_succ_self B⟩) ∈ supportSet Q ∧ (B + 1) ^ Fintype.card ι ≤ (supportSet Q).card ∧
    B * Fintype.card ι ≤ univ.sup (fun j => (Q j).totalDegree) := by
  exact actual_blocks hc (cone e (by omega)) _ Q
    (extend_from_slots (allSlots e) g hg _ (slot_surjection e) he)

theorem open_nonlinear {τ : Type} [Fintype τ] (hn : 2 ≤ n)
    (hc : Faithful B (Set.range (node e))) (P : Forms I K n)
    (H : τ → MvPolynomial (ι × σ) K) (a : τ → ι →₀ ℕ) (d : τ → ℕ)
    (l : ∀ t, Fin (d t + 1) → σ → K)
    (hom : ∀ t x, ∃ c, expand x (H t) = monomial (a t) c)
    (hb : ∀ t, d t + 1 + ∑ i, min (a t i) B ≤ B * Fintype.card ι)
    (g : MvPolynomial (ι × Fin n × I) K) (hg : g ≠ 0) :
    ¬ ∀ u, eval u g ≠ 0 → eval (fun ij => eval u (allSlots e ij))
      (∑ t, H t * ∏ j, residualRead ι (coords e P) (l t j)) = 1 := by
  intro h
  exact nonlinear_exclusion hc (cone e (by omega)) _ H a d l hom hb
    (extend_from_slots (allSlots e) g hg _ (slot_surjection e) h)

end
end PermPaper4Barriers.Grad
