module

public import PermR90P5Border.ComplementaryArcAnd14
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Data.Sym.Card

/-! Character blocks of the ordered-slot differential. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border

def G (n : ℕ) := 2^(n-1)
/- Physical table and sign filter adapted from the project SharedCore and Products. -/
section Products
open Finset MvPolynomial
universe u v

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Idx (n : ℕ) := Cell n →₀ ℕ
abbrev Poly (K : Type u) [Field K] (n : ℕ) := MvPolynomial (Cell n) K
abbrev Parent (K : Type u) (n : ℕ) := Fin n → Cell n → K

structure Table (K : Type u) (n m : ℕ) where
  w : Fin m → K
  L : Fin m → Parent K n

variable (K : Type u) [Field K] (n j : ℕ)

abbrev Hom := ↥(MvPolynomial.homogeneousSubmodule (Cell n) K j)

/-- Boolean signs with the first coordinate fixed to +1. -/
abbrev SigmaN (n : ℕ) := {s : Fin n → Bool // ∀ i : Fin n, i.val = 0 → s i = true}

theorem sigmaCard (n : ℕ) (hn : 0 < n) : Fintype.card (SigmaN n) = 2 ^ (n - 1) := by
  let z : Fin n := ⟨0, hn⟩
  have h (s : Fin n → Bool) : (∀ i : Fin n, i.val = 0 → s i = true) ↔ s z = true :=
    ⟨fun hs => hs z rfl, fun hs i hi => (show i = z from Fin.ext hi) ▸ hs⟩
  unfold SigmaN
  rw [Fintype.card_subtype]
  simp_rw [h]
  simpa only [Fintype.piFinset_univ, card_univ, Fintype.card_bool, Fintype.card_fin] using
    Fintype.card_filter_piFinset_const_eq_of_mem
    (univ : Finset Bool) z (mem_univ true)

variable {K : Type u} [Field K] {n : ℕ}

def linearForm (c : Cell n → K) : Hom K n 1 :=
  ⟨∑ g, c g • X g, (homogeneousSubmodule _ _ _).sum_mem fun g _ =>
    (homogeneousSubmodule _ _ _).smul_mem _ (isHomogeneous_X K g)⟩

theorem coeff_linearForm (c : Cell n → K) (g : Cell n) :
    (linearForm c).val.coeff (Finsupp.single g 1) = c g := by
  simp [linearForm, coeff_X, Finsupp.single_eq_single_iff]

/-- The degree-one coefficient coordinates, with inverse given by the cell coefficients. -/
def linear (K : Type u) [Field K] (n : ℕ) : (Cell n → K) ≃ₗ[K] Hom K n 1 where
  toFun := linearForm
  invFun p g := p.val.coeff (Finsupp.single g 1)
  left_inv c := funext (coeff_linearForm c)
  right_inv p := by
    apply Subtype.ext
    apply MvPolynomial.ext
    intro d
    by_cases hd : d.degree = 1
    · obtain ⟨g, rfl⟩ : d ∈ Set.range (fun g : Cell n => Finsupp.single g 1) := by
        rw [Finsupp.range_single_one]
        exact hd
      exact coeff_linearForm _ _
    · exact (IsHomogeneous.coeff_eq_zero (linearForm _).property hd).trans
        (IsHomogeneous.coeff_eq_zero p.property hd).symm
  map_add' c d := by
    apply Subtype.ext
    simp [linearForm, add_smul, sum_add_distrib]
  map_smul' k c := by
    apply Subtype.ext
    simp [linearForm, smul_sum, mul_smul]

theorem linear_apply (K : Type u) [Field K] (n : ℕ) (c : Cell n → K) :
    (linear K n c).val = ∑ g, c g • X g := rfl

theorem coeff_linear (c : Cell n → K) (g : Cell n) :
    (linear K n c).val.coeff (Finsupp.single g 1) = c g :=
  coeff_linearForm _ _

def term (L : Parent K n) : Hom K n n :=
  ⟨∏ t, (linear K n (L t)).val, by
    simpa using IsHomogeneous.prod univ (fun t => (linear K n (L t)).val)
      (fun _ => 1) (fun t _ => (linear K n (L t)).property)⟩

theorem term_apply (L : Parent K n) :
    (term L).val = ∏ t, (linear K n (L t)).val := rfl

def target (K : Type u) [Field K] (n : ℕ) : Hom K n n :=
  ⟨∑ σ : Equiv.Perm (Fin n), ∏ a, X (a, σ a), by
    refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
    simpa using IsHomogeneous.prod univ (fun a => X (R := K) (a, σ a))
      (fun _ => 1) (fun _ _ => isHomogeneous_X _ _)⟩

theorem target_apply (K : Type u) [Field K] (n : ℕ) :
    (target K n).val = ∑ σ : Equiv.Perm (Fin n), ∏ a, X (a, σ a) := rfl

variable {ι : Type v} [Fintype ι]

def eval (w : ι → K) (L : ι → Parent K n) : Hom K n n :=
  ∑ i, w i • term (L i)

def TrueTable (w : ι → K) (L : ι → Parent K n) : Prop :=
  PermR90P5Border.eval w L = target K n

def RankEq (K : Type u) [Field K] (n : ℕ) : Prop :=
  (∃ T : Table K n (G n), TrueTable T.w T.L) ∧
    ∀ (m : ℕ) (T : Table K n m), TrueTable T.w T.L → G n ≤ m

def counts (f : Fin n → Cell n) : Idx n := ∑ t, Finsupp.single (f t) 1

def Match (α : Idx n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), α = counts (fun a => (a, σ a))

theorem coeff_term (L : Parent K n) (α : Idx n) :
    (term L).val.coeff α = ∑ f : Fin n → Cell n with counts f = α, ∏ t, L t (f t) := by
  simp only [term_apply, linear_apply, smul_eq_C_mul, C_mul_X_eq_monomial]
  rw [Fintype.prod_sum, coeff_sum, sum_filter]
  refine sum_congr rfl fun f _ => ?_
  rw [← monomial_sum_prod, coeff_monomial]
  rfl

theorem counts_graph (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    counts (fun i => (i, σ i)) (a, b) = if σ a = b then 1 else 0 := by
  simp [counts, Finsupp.finsetSum_apply, Finsupp.single_apply, ite_and]

theorem counts_inj :
    Function.Injective (fun σ : Equiv.Perm (Fin n) => counts (fun a => (a, σ a))) := by
  intro σ τ h
  apply Equiv.ext
  intro a
  have := congrArg (fun d : Idx n => d (a, τ a)) h
  simpa [counts_graph] using this

open scoped Classical in
theorem coeff_target (K : Type u) [Field K] (α : Idx n) :
    (target K n).val.coeff α = if Match α then 1 else 0 := by
  have hp (σ : Equiv.Perm (Fin n)) :
      (∏ a, X (a, σ a) : Poly K n) = monomial (counts (fun a => (a, σ a))) 1 :=
    (monomial_sum_one _ _).symm
  rw [target_apply, coeff_sum]
  simp only [hp, coeff_monomial]
  by_cases hm : Match α
  · rw [ite_eq_left hm]
    obtain ⟨σ, rfl⟩ := hm
    simp [counts_inj.eq_iff]
  · rw [ite_eq_right hm]
    exact sum_eq_zero fun σ _ => ite_eq_right fun h => hm ⟨σ, h.symm⟩

open scoped Classical in
theorem table_iff (w : ι → K) (L : ι → Parent K n) :
    TrueTable w L ↔ ∀ α : Idx n, α.degree = n →
      (∑ i, w i * (∑ f : Fin n → Cell n with counts f = α, ∏ t, L i t (f t))) =
        if Match α then 1 else 0 := by
  have hc (α : Idx n) : (PermR90P5Border.eval w L).val.coeff α =
      ∑ i, w i * (∑ f : Fin n → Cell n with counts f = α, ∏ t, L i t (f t)) := by
    simp only [PermR90P5Border.eval, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      coeff_sum, coeff_smul, smul_eq_mul, coeff_term]
  constructor
  · intro h α _
    rw [← hc, show PermR90P5Border.eval w L = target K n from h, coeff_target]
  · intro h
    apply Subtype.ext
    apply MvPolynomial.ext
    intro α
    by_cases ha : α.degree = n
    · rw [hc, coeff_target, h α ha]
    · rw [IsHomogeneous.coeff_eq_zero (PermR90P5Border.eval w L).property ha,
        IsHomogeneous.coeff_eq_zero (target K n).property ha]

theorem nonzeroProduct (L : Parent K n) :
    term L ≠ 0 ↔ ∀ t, L t ≠ 0 := by
  simp only [ne_eq, ← Subtype.coe_inj, term_apply, ZeroMemClass.coe_zero,
    prod_ne_zero_iff, mem_univ, forall_const]
  simp

def rowSign (K : Type u) [Field K] (s : SigmaN n) (i : Fin n) : K :=
  if s.val i then 1 else -1

theorem rowSign_sq (K : Type u) [Field K] (s : SigmaN n) (i : Fin n) :
    rowSign K s i * rowSign K s i = 1 := by
  unfold rowSign
  split <;> simp

def flipRow (i : Fin n) (s : SigmaN n) : SigmaN n :=
  ⟨fun j => if j.val = 0 then s.val j else
    if i.val = 0 ∨ j = i then !(s.val j) else s.val j,
    fun j hj => by simp [hj, s.property j hj]⟩

theorem flipRow_involutive (i : Fin n) : Function.Involutive (flipRow i) := by
  intro s
  apply Subtype.ext
  funext j
  simp only [flipRow]
  split_ifs <;> simp

theorem rowSign_flip (K : Type u) [Field K] (i : Fin n) (s : SigmaN n) (j : Fin n) :
    rowSign K (flipRow i s) j =
      (if i.val = 0 then -1 else 1) * (if j = i then -1 else 1) * rowSign K s j := by
  by_cases hi : i.val = 0 <;> by_cases hji : j = i
  · simp [rowSign, flipRow, hji, hi]
  · have hj : j.val ≠ 0 := fun h => hji (Fin.ext (h.trans hi.symm))
    cases hs : s.val j <;> simp [rowSign, flipRow, hi, hj, hs, hji]
  · cases hs : s.val i <;> simp [rowSign, flipRow, hji, hi, hs]
  · by_cases hj : j.val = 0 <;> simp [rowSign, flipRow, hi, hji, hj]

def rowChar (K : Type u) [Field K] (f : Fin n → Fin n) (s : SigmaN n) : K :=
  ∏ j, rowSign K s j * rowSign K s (f j)

theorem rowChar_perm (K : Type u) [Field K] (σ : Equiv.Perm (Fin n)) (s : SigmaN n) :
    rowChar K σ s = 1 := by
  rw [rowChar, prod_mul_distrib, Equiv.prod_comp σ (rowSign K s), ← prod_mul_distrib]
  simp [rowSign_sq]

theorem rowChar_flip (K : Type u) [Field K] (f : Fin n → Fin n) (i : Fin n)
    (hi : ∀ j, f j ≠ i) (s : SigmaN n) : rowChar K f (flipRow i s) = -rowChar K f s := by
  have h (j : Fin n) :
      rowSign K (flipRow i s) j * rowSign K (flipRow i s) (f j) =
        (if j = i then -1 else 1) * (rowSign K s j * rowSign K s (f j)) := by
    rw [rowSign_flip, rowSign_flip, ite_eq_right (hi j)]
    by_cases hz : i.val = 0 <;> by_cases he : j = i <;> simp [hz, he]
  simp only [rowChar, h]
  rw [prod_mul_distrib, Fintype.prod_ite_eq' i (fun _ => (-1 : K)), neg_one_mul]

theorem rowChar_vanish (K : Type u) [Field K] [CharZero K] (f : Fin n → Fin n)
    (hf : ¬ Function.Bijective f) : ∑ s : SigmaN n, rowChar K f s = 0 := by
  rw [← Finite.surjective_iff_bijective] at hf
  unfold Function.Surjective at hf
  push Not at hf
  obtain ⟨i, hi⟩ := hf
  let e := (flipRow_involutive i).toPerm
  have he : ∑ s, rowChar K f (flipRow i s) = ∑ s, rowChar K f s := Equiv.sum_comp e (rowChar K f)
  simp only [rowChar_flip K f i hi, sum_neg_distrib] at he
  exact neg_eq_self.mp he

/-- Common row scaling and an optional global transpose of a sign product. -/
def signParent (s : SigmaN n) (d : Fin n → Kˣ) (o : Bool) : Parent K n :=
  fun j g =>
    if o then (if g.1 = j then (d g.2 : K) * rowSign K s g.2 else 0)
    else if g.2 = j then (d g.1 : K) * rowSign K s g.1 else 0

def signTerm (s : SigmaN n) (d : Fin n → Kˣ) (o : Bool) : Hom K n n :=
  term (signParent s d o)

theorem signTerm_apply (s : SigmaN n) (d : Fin n → Kˣ) (o : Bool) :
    (signTerm s d o).val =
      ∏ j, ∑ a, ((d a : K) * rowSign K s a) • X (if o then (j, a) else (a, j)) := by
  unfold signTerm
  rw [term_apply]
  refine prod_congr rfl fun j _ => ?_
  rw [linear_apply, Fintype.sum_prod_type]
  cases o with
  | false => simp [signParent, ite_smul]
  | true =>
    rw [sum_comm]
    simp [signParent, ite_smul]

def signWeight (K : Type u) [Field K] (s : SigmaN n) : K :=
  (∏ a, rowSign K s a) / (G n : K)

theorem glynn_word (K : Type u) [Field K] (f : Fin n → Fin n) :
    (∑ s : SigmaN n, signWeight K s •
      ∏ j, rowSign K s (f j) • X (f j, j) : Poly K n) =
      ((∑ s : SigmaN n, rowChar K f s) / (G n : K)) • ∏ j, X (f j, j) := by
  simp_rw [signWeight, Finset.prod_smul, smul_smul, div_mul_eq_mul_div,
    rowChar, prod_mul_distrib, ← sum_smul, div_eq_mul_inv, sum_mul]

theorem glynn_sum (K : Type u) [Field K] [CharZero K] (n : ℕ) (hn : 0 < n) :
    (∑ s : SigmaN n, signWeight K s • (signTerm s (1 : Fin n → Kˣ) false).val) =
      (target K n).val := by
  simp only [signTerm_apply, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, Units.val_one, one_mul]
  simp_rw [Fintype.prod_sum, Finset.smul_sum]
  rw [sum_comm, target_apply]
  simp_rw [glynn_word]
  symm
  refine Fintype.sum_of_injective (fun σ : Equiv.Perm (Fin n) => ⇑σ.symm)
    (fun σ τ h => congrArg Equiv.symm (show σ.symm = τ.symm from Equiv.ext (congrFun h))) _ _ ?_ ?_
  · intro f hf
    have h : ¬ Function.Bijective f := fun hb => hf ⟨(Equiv.ofBijective f hb).symm, rfl⟩
    rw [rowChar_vanish K f h, zero_div, zero_smul]
  · intro σ
    have hg : (G n : K) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
    simp only [rowChar_perm, sum_const, card_univ, sigmaCard n hn, nsmul_eq_mul, mul_one]
    rw [show ((2 ^ (n - 1) : ℕ) : K) = (G n : K) from rfl, div_self hg, one_smul]
    exact Fintype.prod_equiv σ _ _ (fun a => by simp)

/-- Exact ordinary Glynn table, with normalized sign index and explicit weights. -/
theorem glynn (K : Type u) [Field K] [CharZero K] (n : ℕ) (n2 : 2 ≤ n) :
    ∃ e : Fin (G n) ≃ SigmaN n, ∃ T : Table K n (G n), TrueTable T.w T.L ∧
      ∀ i, term (T.L i) = signTerm (e i) (1 : Fin n → Kˣ) false ∧
        T.w i = signWeight K (e i) := by
  have hn : 0 < n := by omega
  let e : Fin (G n) ≃ SigmaN n := (Fintype.equivFinOfCardEq (sigmaCard n hn)).symm
  let T : Table K n (G n) :=
    ⟨fun i => signWeight K (e i), fun i => signParent (e i) 1 false⟩
  refine ⟨e, T, ?_, fun _ => ⟨rfl, rfl⟩⟩
  apply Subtype.ext
  simp only [PermR90P5Border.eval, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  exact (Equiv.sum_comp e (fun s => signWeight K s •
    (signTerm s (1 : Fin n → Kˣ) false).val)).trans (glynn_sum K n hn)

theorem glynn_upper (K : Type u) [Field K] [CharZero K] (n : ℕ) (n2 : 2 ≤ n) :
    ∃ T : Table K n (2 ^ (n - 1)), TrueTable T.w T.L := by
  obtain ⟨_, T, ht, _⟩ := glynn K n n2
  exact ⟨T, ht⟩

open scoped Classical in
theorem glynn_coeff (K : Type u) [Field K] [CharZero K] (n : ℕ) (n2 : 2 ≤ n) :
    ∃ T : Table K n (2 ^ (n - 1)), ∀ α : Idx n,
      (∑ i, T.w i * (∑ f : Fin n → Cell n with counts f = α, ∏ t, T.L i t (f t))) =
        if Match α then 1 else 0 := by
  obtain ⟨T, ht⟩ := glynn_upper K n n2
  refine ⟨T, fun α => ?_⟩
  have h := congrArg (fun p : Hom K n n => p.val.coeff α)
    (show PermR90P5Border.eval T.w T.L = target K n from ht)
  simpa only [PermR90P5Border.eval, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    coeff_sum, coeff_smul, smul_eq_mul, coeff_term, coeff_target] using h


end Products

namespace Tangent
open Module LinearMap Finset

def parent (n : ℕ) := n^3 - n + 1
def total (n : ℕ) := G n * parent n
def tangent (n : ℕ) := total n - (n-1)
def slotNullity (n : ℕ) := (G n + 1)*(n-1)
def parentNullity (n : ℕ) := slotNullity n - G n*(n-1)
def central (n : ℕ) := G n * n^2 - slotNullity n
def off (n : ℕ) := n*(n-1)*(n*G n)
def scaleA (n : ℕ) := n * Nat.choose (2*n-2) (n-1)
def scaleB (n : ℕ) := Nat.choose (2*n-1) n
def scaleCentral (n : ℕ) := (n-1)*scaleA n - (n-2)*scaleB n
def scaleSpan (n : ℕ) := scaleCentral n + n*(n-1)*scaleA n

theorem g_pos (n : ℕ) : 0 < G n := by unfold G; positivity

theorem g_ge_four {n : ℕ} (hn : 3 ≤ n) : 4 ≤ G n :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ n-1 by omega)

theorem square_ge {n : ℕ} (hn : 3 ≤ n) : 2*n ≤ n^2 := by nlinarith

theorem cube_ge {n : ℕ} (hn : 3 ≤ n) : n^2 ≤ n^3 := by
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem parent_count {n : ℕ} (hn : 3 ≤ n) : parent n + (n-1) = n^3 := by
  have := square_ge hn
  have := cube_ge hn
  unfold parent
  omega

theorem total_count {n : ℕ} (hn : 3 ≤ n) :
    total n + G n * (n-1) = G n * n^3 := by rw [total, ← Nat.left_distrib, parent_count hn]

theorem slot_count (n : ℕ) : slotNullity n = G n*(n-1) + (n-1) := by
  rw [slotNullity, Nat.add_mul, one_mul]

theorem parent_kernel (n : ℕ) : parentNullity n = n-1 := by
  rw [parentNullity, slot_count, Nat.add_sub_cancel_left]

theorem kernel_budget {n : ℕ} (hn : 3 ≤ n) : slotNullity n ≤ G n * n^2 := by
  have h := Nat.mul_le_mul_left (G n) (square_ge hn)
  have k := Nat.mul_le_mul_left (G n) (show n-1 ≤ n by omega)
  have t := Nat.mul_le_mul_right n (g_pos n)
  rw [slot_count]
  rw [show G n * (2*n) = G n*n + G n*n by ring] at h
  omega

theorem central_count {n : ℕ} (hn : 3 ≤ n) :
    central n + slotNullity n = G n*n^2 := Nat.sub_add_cancel (kernel_budget hn)

theorem input_count {n : ℕ} (hn : 3 ≤ n) :
    G n * n^2 + off n = G n * n^3 := by
  unfold off
  calc
    _ = G n*n^2*((n-1)+1) := by ring
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]; ring

theorem tangent_count {n : ℕ} (hn : 3 ≤ n) :
    tangent n + slotNullity n = G n * n^3 := by
  have := kernel_budget hn
  have := input_count hn
  have := total_count hn
  rw [tangent,slot_count] at *
  omega

theorem split_rank {n : ℕ} (hn : 3 ≤ n) : central n + off n = tangent n := by
  have := central_count hn
  have := input_count hn
  have := tangent_count hn
  omega

theorem transposed_gain {n : ℕ} (hn : 3 ≤ n) : tangent n + n = total n + 1 := by
  have h := tangent_count hn
  rw [slot_count] at h
  have := total_count hn
  omega

theorem singular_count {n t : ℕ} (hn : 3 ≤ n) (h : tangent n + n ≤ t) :
    total n + 1 ≤ t := by rwa [transposed_gain hn] at h

section Reads
variable {K : Type*} [Field K] {n : ℕ}
abbrev Board (K : Type*) (n : ℕ) := Fin n → Fin n → K

def reading (b : Board K n) (w : Fin n → Fin n) := ∑ j, b j (w j)

def doubleAt (w : Fin n → Fin n) (j k r : Fin n) : Fin n → Fin n :=
  fun l => if l = j ∨ l = k then r else w l

def PairReads (b : Board K n) :=
  ∀ j k : Fin n, j ≠ k → ∃ w : Fin n → Fin n, ∀ i, reading b (doubleAt w j k i) = 0

def TopReads (b : Board K n) := ∀ e : Equiv.Perm (Fin n), reading b e = 0

theorem compare_two {b : Board K n} {w w' : Fin n → Fin n} {j k : Fin n} (h : j ≠ k)
    (h0 : reading b w = 0) (h1 : reading b w' = 0)
    (he : ∀ l, l ≠ j → l ≠ k → w l = w' l) :
    b j (w j) + b k (w k) = b j (w' j) + b k (w' k) := by
  have ht : ∑ l ∈ ({j,k} : Finset (Fin n)), (b l (w l) - b l (w' l)) = 0 := by
    rw [sum_subset (subset_univ _) (f := fun l => b l (w l) - b l (w' l)) ?_,
      sum_sub_distrib]
    · exact sub_eq_zero.mpr (h0.trans h1.symm)
    · intro l _ hl
      simp at hl
      rw [he l hl.1 hl.2, sub_self]
  rw [sum_pair h] at ht
  linear_combination ht

theorem double_compare {b : Board K n} (h : PairReads b) {j k : Fin n}
    (hne : j ≠ k) (i a : Fin n) : b j i + b k i = b j a + b k a := by
  obtain ⟨w,hw⟩ := h j k hne
  have he := compare_two hne (hw i) (hw a) (fun l hj hk => by simp [doubleAt,hj,hk])
  simpa [doubleAt] using he

theorem other_two (hn : 3 ≤ n) (j : Fin n) : ∃ k l : Fin n, j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  let s := (univ : Finset (Fin n)).erase j
  have hs : 1 < s.card := by simp [s]; omega
  obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0 < s.card)
  obtain ⟨l,hl,hkl⟩ := exists_mem_ne hs k
  exact ⟨k,l,(mem_erase.mp hk).1.symm,(mem_erase.mp hl).1.symm,hkl.symm⟩

theorem proper_constant [CharZero K] (hn : 3 ≤ n) {b : Board K n} (h : PairReads b)
    (j i a : Fin n) : b j i = b j a := by
  obtain ⟨k,l,hk,hl,hkl⟩ := other_two hn j
  linear_combination (double_compare h hk i a + double_compare h hl i a -
    double_compare h hkl i a) / 2

theorem proper_trace [CharZero K] (hn : 3 ≤ n) {b : Board K n} (h : PairReads b)
    (a : Fin n) : ∑ j, b j a = 0 := by
  obtain ⟨k,_,hk,_⟩ := other_two hn a
  obtain ⟨w,hw⟩ := h a k hk
  exact (sum_congr rfl (fun j _ => proper_constant hn h j a (doubleAt w a k a j))).trans (hw a)

theorem perm_pair {j k i a : Fin n} (hj : j ≠ k) (hi : i ≠ a) :
    ∃ e : Equiv.Perm (Fin n), e j = i ∧ e k = a := by
  let f := Equiv.swap j i
  have hf : f j = i := Equiv.swap_apply_left _ _
  have hne : i ≠ f k := hf ▸ f.injective.ne hj
  exact ⟨f.trans (Equiv.swap (f k) a),
    by simp [hf, Equiv.swap_apply_of_ne_of_ne hne hi], by simp⟩

theorem top_rectangle {b : Board K n} (h : TopReads b) (j k i a : Fin n) :
    b j i + b k a = b j a + b k i := by
  by_cases hj : j = k
  · subst k; exact add_comm _ _
  by_cases hi : i = a
  · subst a; rfl
  obtain ⟨e,hj',hk'⟩ := perm_pair hj hi
  have h' := compare_two hj (h e) (h ((Equiv.swap j k).trans e))
    (fun l h₁ h₂ => by simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂])
  simpa [hj',hk'] using h'

theorem top_trace {b : Board K n} (h : TopReads b) : ∑ j, b j j = 0 := h (Equiv.refl _)

theorem top_decompose {b : Board K n} (h : TopReads b) (o : Fin n) :
    ∃ a c : Fin n → K, (∑ j, a j) = 0 ∧ c o = 0 ∧
      ∀ j i, b j i = a j + c i - c j := by
  refine ⟨fun j => b j j,fun i => b o i - b o o,top_trace h,sub_self _,?_⟩
  intro j i
  linear_combination top_rectangle h j o i j

theorem top_from_trace (a c : Fin n → K) (h : ∑ j, a j = 0) :
    TopReads (fun j i => a j + c i - c j) := by
  intro e
  rw [reading,sum_sub_distrib,sum_add_distrib,h,zero_add,Equiv.sum_comp,sub_self]

theorem proper_from_trace (a : Fin n → K) (h : ∑ j, a j = 0) :
    PairReads (fun j _ => a j) := fun _ _ _ => ⟨_root_.id,fun _ => h⟩
end Reads

section Gauge
variable {K : Type*} [Field K] {n : ℕ}

def traceForm (K : Type*) [Field K] (n : ℕ) : Dual K (Fin n → K) :=
  ∑ j, LinearMap.proj j

theorem trace_apply (v : Fin n → K) : traceForm K n v = ∑ j, v j := by
  simp [traceForm, LinearMap.sum_apply]

theorem trace_dim (K : Type*) [Field K] (o : Fin n) :
    finrank K (ker (traceForm K n)) = n-1 := by
  have hn : traceForm K n ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (fun j => if j = o then 1 else 0)
    simp [trace_apply] at he
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [finrank_pi,Fintype.card_fin] at hd
  omega

def ev (K : Type*) [Field K] (o : Fin n) : Dual K (Fin n → K) := LinearMap.proj o

theorem ev_dim (K : Type*) [Field K] (o : Fin n) : finrank K (ker (ev K o)) = n-1 := by
  have hn : ev K o ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (fun _ => 1)
    simp [ev] at he
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [finrank_pi,Fintype.card_fin] at hd
  omega

variable {S : Type*} [DecidableEq S]
abbrev Gauges (K S : Type*) [Field K] (o : Fin n) :=
  (S → ker (traceForm K n)) × ker (ev K o)

def gauge (K : Type*) [Field K] (o : Fin n) (top : S) :
    Gauges K S o →ₗ[K] (S → Board K n) where
  toFun v s j i := (v.1 s).val j + if s = top then v.2.val i - v.2.val j else 0
  map_add' a b := by
    funext s j i
    by_cases h : s = top <;> simp [h]; ring
  map_smul' a b := by
    funext s j i
    by_cases h : s = top <;> simp [h]; ring

theorem gauge_diag (o : Fin n) (top : S) (v : Gauges K S o) (s : S) (j : Fin n) :
    gauge K o top v s j j = (v.1 s).val j := by simp [gauge]

theorem gauge_row (o : Fin n) (top : S) (v : Gauges K S o) (i : Fin n) :
    gauge K o top v top o i - gauge K o top v top o o = v.2.val i := by
  have h : v.2.val o = 0 := v.2.property
  simp [gauge,h]

theorem gauge_injective (K : Type*) [Field K] (o : Fin n) (top : S) :
    Function.Injective (gauge K o top) := by
  intro v w h
  apply Prod.ext
  · funext s
    apply Subtype.ext
    funext j
    rw [← gauge_diag o top v, ← gauge_diag o top w,h]
  · apply Subtype.ext
    funext i
    rw [← gauge_row o top v, ← gauge_row o top w,h]

theorem gauge_dim [Fintype S] (K : Type*) [Field K] (o : Fin n) (top : S) :
    finrank K (range (gauge K o top)) = (Fintype.card S+1)*(n-1) := by
  rw [finrank_range_of_inj (gauge_injective K o top)]
  simp [Gauges,finrank_prod,finrank_pi_fintype,trace_dim K o,ev_dim,add_mul]

def ReadKernel (top : S) (b : S → Board K n) :=
  TopReads (b top) ∧ ∀ s, s ≠ top → PairReads (b s)

theorem gauge_reads (o : Fin n) (top : S) (v : Gauges K S o) :
    ReadKernel top (gauge K o top v) := by
  have h (s : S) : ∑ j, (v.1 s).val j = 0 := by
    rw [← trace_apply]; exact (v.1 s).property
  constructor
  · have he : gauge K o top v top =
        fun j i => (v.1 top).val j + v.2.val i - v.2.val j := by
      funext j i; simp [gauge,add_sub_assoc]
    rw [he]
    exact top_from_trace _ _ (h top)
  · intro s hs
    have he : gauge K o top v s = fun j _ => (v.1 s).val j := by
      funext j i; simp [gauge,hs]
    rw [he]
    exact proper_from_trace _ (h s)

theorem gauge_iff [CharZero K] (hn : 3 ≤ n) (o : Fin n) (top : S) (b : S → Board K n) :
    b ∈ range (gauge K o top) ↔ ReadKernel top b := by
  constructor
  · rintro ⟨v,rfl⟩; exact gauge_reads o top v
  rintro ⟨ht,hp⟩
  have hd (s : S) : (fun j => b s j j) ∈ ker (traceForm K n) := by
    rw [mem_ker,trace_apply]
    by_cases hs : s = top
    · subst s; exact top_trace ht
    exact (sum_congr rfl (fun j _ => proper_constant hn (hp s hs) j j o)).trans
      (proper_trace hn (hp s hs) o)
  let c : ker (ev K o) := ⟨fun i => b top o i - b top o o,sub_self _⟩
  refine ⟨(fun s => ⟨_,hd s⟩, c),?_⟩
  funext s j i
  by_cases hs : s = top
  · subst s
    simp [gauge,c]
    linear_combination -top_rectangle ht j o i j
  · simp [gauge,hs,proper_constant hn (hp s hs) j j i]

theorem central_rank {V : Type*} [AddCommGroup V] [Module K V] [CharZero K] [Fintype S]
    (hn : 3 ≤ n) (o : Fin n) (top : S) (hS : Fintype.card S = G n)
    (L : (S → Board K n) →ₗ[K] V) (reads : ∀ b, L b = 0 ↔ ReadKernel top b) :
    finrank K (range L) = central n := by
  have hk : ker L = range (gauge K o top) := by
    ext b
    rw [mem_ker,reads,gauge_iff hn]
  have h := L.finrank_range_add_finrank_ker
  rw [hk,gauge_dim,hS] at h
  have hv : finrank K (S → Board K n) = G n * n^2 := by
    simp [Board,finrank_pi_fintype,hS,sq]
  rw [hv] at h
  unfold central slotNullity
  omega
end Gauge
section Walsh
variable {K : Type*} [Field K] {n : ℕ}

abbrev Sector (o : Fin n) := ↥((univ.erase o).powerset)

def full (o : Fin n) : Sector o := ⟨univ.erase o, mem_powerset.mpr (by rfl)⟩

theorem sector_card (o : Fin n) : Fintype.card (Sector o) = G n := by
  unfold Sector; rw [Fintype.card_coe,card_powerset]; simp [G]

variable {o : Fin n}

def chi (K : Type*) [Field K] (S : Sector o) (s : SigmaN n) := ∏ i ∈ S.val, rowSign K s i

theorem chi_sq (K : Type*) [Field K] (S : Sector o) (s : SigmaN n) :
    chi K S s * chi K S s = 1 := by simp [chi, ← prod_mul_distrib,rowSign_sq]

theorem full_apply (K : Type*) [Field K] (ho : o.val = 0) (s : SigmaN n) :
    chi K (full o) s = ∏ i, rowSign K s i := by
  have h := mul_prod_erase univ (rowSign K s) (mem_univ o)
  rw [show rowSign K s o = 1 by simp [rowSign,s.property o ho], one_mul] at h
  exact h

theorem chi_flip (K : Type*) [Field K] (S : Sector o) (s : SigmaN n) (i : Fin n)
    (hi : i.val ≠ 0) :
    chi K S (flipRow i s) = (if i ∈ S.val then -1 else 1) * chi K S s := by
  simp only [chi,rowSign_flip,ite_eq_right hi,one_mul,prod_mul_distrib,prod_ite_eq']

theorem chi_cancel [CharZero K] (ho : o.val = 0) (S T : Sector o) (i : Fin n)
    (hi : i ∈ S.val) (ht : i ∉ T.val) : ∑ s, chi K S s * chi K T s = 0 := by
  have hn : i.val ≠ 0 :=
    fun h => (mem_erase.mp (mem_powerset.mp S.property hi)).1 (Fin.ext (h.trans ho.symm))
  let e := (flipRow_involutive i).toPerm
  have he : ∑ s, chi K S (flipRow i s) * chi K T (flipRow i s) =
      ∑ s, chi K S s * chi K T s := Equiv.sum_comp e (fun s => chi K S s * chi K T s)
  simp only [chi_flip K _ _ _ hn,ite_eq_left hi,ite_eq_right ht,one_mul,neg_mul,
    sum_neg_distrib] at he
  exact neg_eq_self.mp he

theorem orthogonal (K : Type*) [Field K] [CharZero K] (ho : o.val = 0) (S T : Sector o) :
    ∑ s, chi K S s * chi K T s = if S = T then (G n : K) else 0 := by
  by_cases h : S = T
  · subst T
    simp [chi_sq, sigmaCard n (Nat.zero_le o.val |>.trans_lt o.isLt), G]
  rw [ite_eq_right h]
  have ne : ¬ ∀ i, i ∈ S.val ↔ i ∈ T.val := fun he => h (Subtype.ext (Finset.ext he))
  push Not at ne
  obtain ⟨i,hi⟩ := ne
  rcases hi with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact chi_cancel ho S T i hs ht
  simp_rw [mul_comm (chi K S _) (chi K T _)]
  exact chi_cancel ho T S i ht hs

def walsh (K : Type*) [Field K] (o : Fin n) : (SigmaN n → K) →ₗ[K] (Sector o → K) where
  toFun v S := ∑ s, chi K S s * v s
  map_add' x y := by funext S; simp [mul_add,sum_add_distrib]
  map_smul' c x := by funext S; simp [mul_sum,mul_left_comm]

theorem walsh_basis [CharZero K] (ho : o.val = 0) (T : Sector o) (x : K) (S : Sector o) :
    walsh K o (fun s => chi K T s * x / (G n : K)) S = if S = T then x else 0 := by
  have hx : (G n : K) ≠ 0 := by exact_mod_cast (g_pos n).ne'
  change (∑ s, chi K S s * (chi K T s * x / (G n : K))) = _
  simp_rw [div_eq_mul_inv,← mul_assoc,← sum_mul,orthogonal K ho]
  split <;> simp [hx,mul_comm]

theorem walsh_surj (K : Type*) [Field K] [CharZero K] (ho : o.val = 0) :
    Function.Surjective (walsh K o) := by
  intro b
  refine ⟨∑ T : Sector o, (fun s => chi K T s * b T / (G n : K)), ?_⟩
  funext S
  rw [map_sum, Finset.sum_apply]
  simp [walsh_basis ho]

theorem walsh_inj (K : Type*) [Field K] [CharZero K] (ho : o.val = 0) :
    Function.Injective (walsh K o) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr (walsh_surj K ho)
  rw [finrank_pi,finrank_pi,sector_card,sigmaCard n (Nat.zero_le o.val |>.trans_lt o.isLt)]; rfl

theorem top_only [CharZero K] (ho : o.val = 0) (v : SigmaN n → K)
    (hv : ∀ S : Sector o, S ≠ full o → walsh K o v S = 0) :
    ∃ a, ∀ s, v s = chi K (full o) s * a := by
  let x := walsh K o v (full o)
  have he : v = fun s => chi K (full o) s * x / (G n : K) := by
    apply walsh_inj K ho
    funext S
    rw [walsh_basis ho]
    split
    · subst S; rfl
    · exact hv _ (by assumption)
  exact ⟨x/(G n : K),fun s => by rw [he]; simp [mul_div_assoc]⟩

end Walsh

section Physical
variable {K : Type*} [Field K] {n : ℕ} {o : Fin n}

def rest (j k : Fin n) := (univ : Finset (Fin n)) \ {j,k}

theorem rest_size {j k : Fin n} (h : j ≠ k) : (rest j k).card = n-2 := by
  simp [rest,card_sdiff_of_subset,h]

theorem proper_size {S : Sector o} (h : S ≠ full o) : S.val.card ≤ n-2 := by
  have ss : S.val ⊂ univ.erase o :=
    (mem_powerset.mp S.property).ssubset_of_ne (fun he => h (Subtype.ext he))
  have hc := card_lt_card ss
  simp at hc
  omega

theorem place (K : Type*) [Field K] (ho : o.val = 0) {S : Sector o} (h : S ≠ full o)
    {j k : Fin n} (hj : j ≠ k) :
    ∃ w : Fin n → Fin n, ∀ s, ∏ l ∈ rest j k, rowSign K s (w l) = chi K S s := by
  classical
  obtain ⟨e⟩ : Nonempty (↥S.val ↪ ↥(rest j k)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe,Fintype.card_coe,rest_size hj]; exact proper_size h)
  let f : ↥S.val → Fin n := fun x => (e x).val
  have hf : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  let w := fun l => if he : ∃ x, f x = l then he.choose.val else o
  have hw (x) : w (f x) = x.val := by
    have he : ∃ a, f a = f x := ⟨x,rfl⟩
    simp only [w,dite_eq_left he,hf he.choose_spec]
  refine ⟨w,fun s => ?_⟩
  have sub : univ.image f ⊆ rest j k := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact (e x).property
  rw [← prod_subset sub (f := fun l => rowSign K s (w l)) ?_,prod_image hf.injOn]
  · simp only [hw,chi]
    exact prod_attach S.val (rowSign K s)
  · intro x _ hx
    have he : ¬ ∃ a, f a = x := by simpa using hx
    simp only [w,dite_eq_right he,rowSign,s.property o ho,↓reduceIte]

theorem pair_product (K : Type*) [Field K] {j k : Fin n} (h : j ≠ k)
    (w : Fin n → Fin n) (i : Fin n) (s : SigmaN n) :
    ∏ l, rowSign K s (doubleAt w j k i l) = ∏ l ∈ rest j k, rowSign K s (w l) := by
  rw [← prod_sdiff (subset_univ ({j,k} : Finset (Fin n))),prod_pair h]
  simp only [doubleAt, true_or, or_true, ↓reduceIte, rowSign_sq, mul_one]
  apply prod_congr rfl
  intro l hl
  simp at hl
  simp [hl]

def core (K : Type*) [Field K] (n : ℕ) :
    (SigmaN n → Board K n) →ₗ[K] ((Fin n → Fin n) → K) where
  toFun b w := ∑ s, (∏ j, rowSign K s (w j)) * reading (b s) w
  map_add' a b := by funext w; simp [reading,sum_add_distrib,mul_add]
  map_smul' c b := by funext w; simp [reading,mul_sum,mul_left_comm]

def transform (K : Type*) [Field K] (o : Fin n) :
    (SigmaN n → Board K n) →ₗ[K] (Sector o → Board K n) where
  toFun b S j i := walsh K o (fun s => b s j i) S
  map_add' a b := by funext S j i; simp [walsh,mul_add,sum_add_distrib]
  map_smul' c b := by funext S j i; simp [walsh,mul_sum,mul_left_comm]

theorem transform_inj (K : Type*) [Field K] [CharZero K] (ho : o.val = 0) :
    Function.Injective (transform K o) := by
  intro a b he
  funext s j i
  have h := walsh_inj K ho (a₁ := fun t => a t j i) (a₂ := fun t => b t j i)
    (funext fun S => congrFun (congrFun (congrFun he S) j) i)
  exact congrFun h s

theorem transform_surj (K : Type*) [Field K] [CharZero K] (ho : o.val = 0) :
    Function.Surjective (transform K o) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (transform_inj K ho)
  simp only [finrank_pi_fintype,sum_const,card_univ,sector_card,
    sigmaCard n (Nat.zero_le o.val |>.trans_lt o.isLt),G]

theorem read_transform (b : SigmaN n → Board K n) (S : Sector o) (w : Fin n → Fin n)
    (hw : ∀ s, ∏ l, rowSign K s (w l) = chi K S s) :
    reading (transform K o b S) w = core K n b w := by
  simp only [reading,transform,walsh,core, coe_mk, AddHom.coe_mk,hw,mul_sum]
  rw [sum_comm]

theorem core_reads (ho : o.val = 0) (b : SigmaN n → Board K n) (h : core K n b = 0) :
    ReadKernel (full o) (transform K o b) := by
  constructor
  · intro e
    rw [read_transform b _ _ (fun s => by rw [Equiv.prod_comp,full_apply K ho]),h]
    rfl
  · intro S hS j k hj
    obtain ⟨w,hw⟩ := place K ho hS hj
    refine ⟨w,fun i => ?_⟩
    rw [read_transform b _ _ (fun s => by rw [pair_product K hj,hw]),h]
    rfl
end Physical

section Differential
variable {K : Type*} [Field K] {n : ℕ} {o : Fin n}

theorem walsh_read (o : Fin n) (b : SigmaN n → Board K n) (w : Fin n → Fin n)
    (S : Sector o) :
    walsh K o (fun s => reading (b s) w) S = reading (transform K o b S) w := by
  simp only [reading,transform,walsh,coe_mk,AddHom.coe_mk,mul_sum]
  rw [sum_comm]

theorem core_iff [CharZero K] (hn : 3 ≤ n) (ho : o.val = 0) (b : SigmaN n → Board K n) :
    core K n b = 0 ↔ ReadKernel (full o) (transform K o b) := by
  refine ⟨core_reads ho b, fun h => ?_⟩
  funext w
  by_cases hw : Function.Bijective w
  · let e := Equiv.ofBijective w hw
    have he := read_transform b (full o) e (fun s => by rw [Equiv.prod_comp,full_apply K ho])
    exact he.symm.trans (h.1 e)
  have hp (S : Sector o) (hs : S ≠ full o) :
      walsh K o (fun s => reading (b s) w) S = 0 := by
    rw [walsh_read]
    exact (sum_congr rfl (fun j _ => proper_constant hn (h.2 S hs) j (w j) o)).trans
      (proper_trace hn (h.2 S hs) o)
  obtain ⟨a,ha⟩ := top_only ho _ hp
  change (∑ s, (∏ j, rowSign K s (w j)) * reading (b s) w) = 0
  calc
    _ = ∑ s, rowChar K w s * a := by
      apply sum_congr rfl
      intro s _
      rw [ha s,full_apply K ho,rowChar,prod_mul_distrib]
      ring
    _ = 0 := by rw [← sum_mul,rowChar_vanish K w hw,zero_mul]

theorem core_rank (K : Type*) [Field K] [CharZero K] (n : ℕ) (hn : 3 ≤ n) :
    finrank K (range (core K n)) = central n := by
  let o : Fin n := ⟨0,by omega⟩
  let e := LinearEquiv.ofBijective (transform K o) ⟨transform_inj K (o := o) rfl,
    transform_surj K (o := o) rfl⟩
  have h := central_rank (K := K) hn o (full o) (sector_card o)
    ((core K n).comp e.symm.toLinearMap) (by
      intro b
      rw [comp_apply,core_iff hn (show o.val = 0 from rfl)]
      change ReadKernel _ (e (e.symm b)) ↔ _
      rw [e.apply_symm_apply])
  rw [range_comp,LinearMap.range_eq_top.mpr e.symm.surjective,Submodule.map_top] at h
  exact h

def quad (a : SigmaN n → Fin n → K) (s : SigmaN n) (i j : Fin n) :=
  rowSign K s i * a s j + rowSign K s j * a s i

/-- Polarized coefficients at the doubled column (twice the coefficient on the diagonal). -/
def displaced (K : Type*) [Field K] (j k : Fin n) :
    (SigmaN n → Fin n → K) →ₗ[K] ((Fin n → Fin n) → Fin n → Fin n → K) where
  toFun a w i l := ∑ s, (∏ r ∈ rest j k, rowSign K s (w r)) * quad a s i l
  map_add' a b := by
    funext w i l
    simp only [Pi.add_apply,quad,← sum_add_distrib]
    exact sum_congr rfl (fun s _ => by ring)
  map_smul' c a := by
    funext w i l
    simp only [Pi.smul_apply,quad,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl (fun s _ => by ring)

theorem displaced_top [CharZero K] (ho : o.val = 0) {j k : Fin n} (hj : j ≠ k)
    {a : SigmaN n → Fin n → K} (h : displaced K j k a = 0) (i l : Fin n) :
    ∃ q, ∀ s, quad a s i l = chi K (full o) s * q := by
  apply top_only ho (fun s => quad a s i l)
  intro S hs
  obtain ⟨w,hw⟩ := place K ho hs hj
  have hz := congrFun (congrFun (congrFun h w) i) l
  simpa only [displaced,walsh,coe_mk,AddHom.coe_mk,hw,Pi.zero_apply] using hz

theorem quad_pair (a : SigmaN n → Fin n → K) (s : SigmaN n) (i l : Fin n) :
    quad a s i i + quad a s l l =
      2 * (rowSign K s i * rowSign K s l) * quad a s i l := by
  unfold quad
  linear_combination -2 * rowSign K s l * a s l * rowSign_sq K s i -
    2 * rowSign K s i * a s i * rowSign_sq K s l

theorem sign_flip_product (K : Type*) [Field K] {i l : Fin n} (hi : i ≠ l) (s : SigmaN n) :
    rowSign K (flipRow i s) i * rowSign K (flipRow i s) l =
      -(rowSign K s i * rowSign K s l) := by
  rw [rowSign_flip,rowSign_flip]
  by_cases h : i.val = 0 <;> simp [h,hi.symm]

theorem kill_diagonals [CharZero K] (o : Fin n) (a : SigmaN n → Fin n → K)
    (q : Board K n) (hq : ∀ i l s, quad a s i l = chi K (full o) s * q i l)
    {i l : Fin n} (hi : i ≠ l) : q i i + q l l = 0 := by
  have he (s : SigmaN n) : q i i + q l l = 2*(rowSign K s i * rowSign K s l)*q i l := by
    have hs := quad_pair a s i l
    simp only [hq] at hs
    have hn : chi K (full o) s ≠ 0 := by
      intro h
      have := chi_sq K (full o) s
      simp [h] at this
    apply mul_left_cancel₀ hn
    linear_combination hs
  let s : SigmaN n := ⟨fun _ => true,fun _ _ => rfl⟩
  have hf := he (flipRow i s)
  rw [sign_flip_product K hi] at hf
  linear_combination (he s + hf) / 2

theorem displaced_injective (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n)
    {j k : Fin n} (hj : j ≠ k) : Function.Injective (displaced K j k) := by
  rw [← ker_eq_bot,eq_bot_iff]
  intro a ha
  let o : Fin n := ⟨0,by omega⟩
  choose q hq using displaced_top (show o.val = 0 from rfl) hj (mem_ker.mp ha)
  have hz := @kill_diagonals K _ n _ o a q hq
  change a = 0
  funext s i
  obtain ⟨r,l,hr,hl,hrl⟩ := other_two hn i
  have h0 : q i i = 0 := by linear_combination (hz hr + hz hl - hz hrl) / 2
  have he := hq i i s
  rw [quad,h0,mul_zero] at he
  change a s i = 0
  linear_combination rowSign K s i / 2 * he - a s i * rowSign_sq K s i

theorem displaced_rank (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n)
    {j k : Fin n} (hj : j ≠ k) :
    finrank K (range (displaced K j k)) = n*G n := by
  rw [finrank_range_of_inj (displaced_injective K hn hj)]
  simp only [finrank_pi_fintype,finrank_self,sum_const,card_univ,Fintype.card_fin,
    sigmaCard n (by omega),smul_eq_mul,G]
  ring

end Differential


section Assemble
variable {K : Type*} [Field K] {n : ℕ}

abbrev Channel (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}
abbrev Slots (K : Type*) (n : ℕ) := (SigmaN n → Board K n) ×
  (Channel n → SigmaN n → Fin n → K)
abbrev Output (K : Type*) (n : ℕ) := ((Fin n → Fin n) → K) ×
  (Channel n → (Fin n → Fin n) → Fin n → Fin n → K)

theorem channels (n : ℕ) : Fintype.card (Channel n) = n*(n-1) := by
  let e : Channel n ≃ (Σ i : Fin n, {j : Fin n // i ≠ j}) :=
    ⟨fun p => ⟨p.val.1,p.val.2,p.property⟩, fun p => ⟨(p.1,p.2.val),p.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_sigma]
  have h (i : Fin n) : Fintype.card {j : Fin n // i ≠ j} = n-1 := by
    rw [Fintype.card_subtype]
    rw [show univ.filter (fun j => i ≠ j) = univ.erase i by ext j; simp [Ne,eq_comm]]
    simp
  simp [h]

/-- Domain coordinates absorb the nonzero parent weights and row signs at in-column slots.
The two output components use distinct column multiplicities. -/
def differential (K : Type*) [Field K] (n : ℕ) : Slots K n →ₗ[K] Output K n where
  toFun a := (core K n a.1,fun p => displaced K p.val.1 p.val.2 (a.2 p))
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

theorem diff_zero [CharZero K] (hn : 3 ≤ n) (x : Slots K n) :
    differential K n x = 0 ↔ core K n x.1 = 0 ∧ x.2 = 0 := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h,?_⟩
    funext p
    apply displaced_injective K hn p.property
    rw [Pi.zero_apply,map_zero]
    exact congrFun (congrArg Prod.snd h) p
  · rintro ⟨h,k⟩
    apply Prod.ext
    · exact h
    · funext p
      change displaced K _ _ (x.2 p) = 0
      rw [k,Pi.zero_apply,map_zero]

theorem slots_dim (K : Type*) [Field K] (hn : 3 ≤ n) : finrank K (Slots K n) = G n*n^3 := by
  rw [← input_count hn]
  simp only [Slots,Board,finrank_prod,finrank_pi_fintype,finrank_self,sum_const,card_univ,
    channels,Fintype.card_fin,sigmaCard n (by omega),smul_eq_mul,off,G]
  ring

theorem core_nullity (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n) :
    finrank K (ker (core K n)) = slotNullity n := by
  have h := (core K n).finrank_range_add_finrank_ker
  rw [core_rank K n hn] at h
  have he : finrank K (SigmaN n → Board K n) = G n*n^2 := by
    simp [Board,finrank_pi_fintype,sigmaCard n (by omega),sq,G]
  rw [he] at h
  have := central_count hn
  omega

theorem ordered_kernel (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n) :
    finrank K (ker (differential K n)) = (G n+1)*(n-1) := by
  let f : ker (core K n) →ₗ[K] Slots K n :=
    (LinearMap.inl K _ _).comp (ker (core K n)).subtype
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  have he : ker (differential K n) = range f := by
    ext x
    rw [mem_ker,diff_zero hn]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨⟨x.1,h⟩,Prod.ext rfl k.symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y.property,rfl⟩
  rw [he,finrank_range_of_inj hi,core_nullity K hn]
  rfl

theorem differential_rank (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n) :
    finrank K (range (differential K n)) = total n - (n-1) := by
  have h := (differential K n).finrank_range_add_finrank_ker
  rw [ordered_kernel K hn,slots_dim K hn] at h
  exact Nat.add_right_cancel (h.trans (tangent_count hn).symm)

theorem parent_direct_sum_kernel (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n) :
    finrank K (ker (differential K n)) - G n*(n-1) = n-1 := by
  rw [ordered_kernel K hn]
  exact parent_kernel n

theorem weighted_kernel (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n) :
    finrank K (ker (differential K n)) + G n = (G n+1)*(n-1) + G n := by
  rw [ordered_kernel K hn]

theorem single_gauge_dim (K : Type*) [Field K] (hn : 3 ≤ n) :
    finrank K (Fin n → Board K n) - finrank K (ker (traceForm K n)) = parent n := by
  have h : finrank K (Fin n → Board K n) = n^3 := by
    simp [Board,finrank_pi_fintype]
    ring
  rw [h,trace_dim K ⟨0,by omega⟩]
  have := parent_count hn
  omega

theorem transpose_bound {T : Type*} [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    (hn : 3 ≤ n) (π : T →ₗ[K] (Fin n → K)) (E : Submodule K T)
    (h0 : E ≤ ker π) (hd : finrank K E = tangent n)
    (unit : ∀ j : Fin n, ∃ v, ∀ i, π v i = if j = i then 1 else 0) :
    total n + 1 ≤ finrank K T := by
  choose v hv using unit
  have sur : Function.Surjective π := by
    intro f
    refine ⟨∑ j, f j • v j, ?_⟩
    funext i
    simp [map_sum,Finset.sum_apply,hv]
  have h := π.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr sur,finrank_top,finrank_pi,Fintype.card_fin] at h
  have := Submodule.finrank_mono h0
  apply singular_count hn
  omega

end Assemble


section Scaling
variable {K : Type*} [Field K] [CharZero K]

/-- The two braid words on three adjacent entries. -/
theorem braid_zero {α : Type*} (t : α → α → α → K)
    (pos : ∀ a b c, t a b c = t b a c)
    (neg : ∀ a b c, t a b c = -t a c b) (a b c : α) : t a b c = 0 := by
  linear_combination (pos a b c + neg b a c - pos b c a +
    neg a b c - pos a c b - neg c a b) / 2

theorem scaling_injective {α : Type*} (t : α → α → α → K)
    (pos : ∀ a b c, t a b c = t b a c)
    (h : ∀ a b c, t a b c + t a c b = 0) : t = 0 := by
  funext a b c
  exact braid_zero t pos (fun i j k => eq_neg_of_add_eq_zero_left (h i j k)) a b c

theorem single_weight {n u : ℕ} (hn : 3 ≤ n) (hu : 1 ≤ u) :
    1 + (n-1)*(u-1) + (n-2) = (n-1)*u := by
  rw [Nat.mul_sub_left_distrib, mul_one]
  have := Nat.mul_le_mul_left (n-1) hu
  omega

theorem central_sum {β : Type*} [Fintype β] {n : ℕ} (hn : 3 ≤ n) (u : β → ℕ)
    (hu : ∀ i, 1 ≤ u i) (count : Fintype.card β = scaleB n)
    (rows : ∑ i, u i = scaleA n) :
    ∑ i, (1+(n-1)*(u i-1)) = scaleCentral n := by
  have h := sum_congr (s₁ := univ) rfl (fun i _ => single_weight hn (hu i))
  rw [sum_add_distrib,sum_const,card_univ,count,smul_eq_mul,← mul_sum,rows,mul_comm (scaleB n)] at h
  unfold scaleCentral
  omega

theorem scaling_sum {β : Type*} [Fintype β] {n : ℕ} (hn : 3 ≤ n) (u : β → ℕ)
    (hu : ∀ i, 1 ≤ u i) (count : Fintype.card β = scaleB n)
    (rows : ∑ i, u i = scaleA n) :
    (∑ i, (1+(n-1)*(u i-1))) + (∑ _ : Channel n, scaleA n) = scaleSpan n := by
  rw [central_sum hn u hu count rows,sum_const,card_univ,channels,smul_eq_mul]
  rfl

omit [CharZero K] in
theorem transverse_difference (x y z : K) : (2*x+z)-(2*y+z) = 2*(x-y) := by ring

theorem transverse_zero {n : ℕ} (hn : 3 ≤ n) (v : Fin n → K) (hs : ∑ i, v i = 0)
    (he : ∀ i j, 2*(v i - v j) = 0) : v = 0 := by
  funext i
  have h (j) : v j = v i :=
    sub_eq_zero.mp ((mul_eq_zero.mp (he j i)).resolve_left (by norm_num))
  have hz : (n : K) * v i = 0 := by simpa [h] using hs
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast (by omega : n ≠ 0))

end Scaling

theorem values3 : total 3 = 100 ∧ tangent 3 = 98 ∧ slotNullity 3 = 10 ∧
    scaleSpan 3 = 134 := by decide

theorem values4 : total 4 = 488 ∧ tangent 4 = 485 ∧ slotNullity 4 = 27 ∧
    scaleSpan 4 = 1130 := by decide

theorem values5 : total 5 = 1936 ∧ tangent 5 = 1932 ∧ slotNullity 5 = 68 ∧
    scaleSpan 5 = 8022 := by decide

theorem values6 : total 6 = 6752 ∧ tangent 6 = 6747 ∧ slotNullity 6 = 165 ∧
    scaleSpan 6 = 51072 := by decide

theorem values10 : total 10 = 507392 ∧ tangent 10 = 507383 ∧ slotNullity 10 = 4617 ∧
    scaleSpan 10 = 47394776 := by decide +kernel

theorem differential3 (K : Type*) [Field K] [CharZero K] :
    finrank K (range (differential K 3)) = 98 := (differential_rank K le_rfl).trans values3.2.1

theorem differential4 (K : Type*) [Field K] [CharZero K] :
    finrank K (range (differential K 4)) = 485 :=
  (differential_rank K (by decide : 3 ≤ 4)).trans values4.2.1

theorem differential5 (K : Type*) [Field K] [CharZero K] :
    finrank K (range (differential K 5)) = 1932 :=
  (differential_rank K (by decide : 3 ≤ 5)).trans values5.2.1

theorem differential6 (K : Type*) [Field K] [CharZero K] :
    finrank K (range (differential K 6)) = 6747 :=
  (differential_rank K (by decide : 3 ≤ 6)).trans values6.2.1


namespace Physical
open MvPolynomial
variable {K : Type*} [Field K] {n : ℕ}

def column (j : Fin n) (v : Fin n → K) : Poly K n := ∑ i, v i • X (i,j)

def moveSlot (s : SigmaN n) (j k : Fin n) (v : Fin n → K) :=
  column k v * ∏ l ∈ univ.erase j, column l (rowSign K s)

def within (s : SigmaN n) (b : Board K n) :=
  ∑ j, moveSlot s j j (fun i => rowSign K s i * b j i)

def derivative (K : Type*) [Field K] (n : ℕ) : Slots K n →ₗ[K] Poly K n where
  toFun b := (∑ s, within s (b.1 s)) +
    ∑ p : Channel n, ∑ s, moveSlot s p.val.1 p.val.2 (b.2 p s)
  map_add' b c := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,within,moveSlot,column,mul_add,add_smul,
      sum_add_distrib,add_mul]
    abel
  map_smul' a b := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,within,moveSlot,
      column,smul_eq_mul,smul_add,smul_sum,← smul_mul_assoc,smul_smul,mul_left_comm a]

def readAt (x : Cell n → K) : Poly K n →ₗ[K] K := (MvPolynomial.aeval x).toLinearMap

theorem read_mul (x : Cell n → K) (P Q : Poly K n) :
    readAt x (P*Q) = readAt x P * readAt x Q := by
  exact map_mul (MvPolynomial.aeval x) _ _

theorem read_prod (x : Cell n → K) (S : Finset (Fin n)) (P : Fin n → Poly K n) :
    readAt x (∏ i ∈ S, P i) = ∏ i ∈ S, readAt x (P i) := by
  exact map_prod (MvPolynomial.aeval x) _ _

theorem read_column (x : Cell n → K) (j : Fin n) (v : Fin n → K) :
    readAt x (column j v) = ∑ i, v i * x (i,j) := by
  simp [column,readAt]

def pick (K : Type*) [Field K] (i : Fin n) : Fin n → K := fun j => if i = j then 1 else 0

def point (p : Channel n) (w : Fin n → Fin n) (x : Fin n → K) (g : Cell n) :=
  if g.2 = p.val.1 then 0 else if g.2 = p.val.2 then x g.1 else pick K (w g.2) g.1

def polarization (K : Type*) [Field K] (p : Channel n) (w : Fin n → Fin n)
    (i l : Fin n) : Poly K n →ₗ[K] K :=
  readAt (point p w (pick K i + pick K l)) - readAt (point p w (pick K i)) -
  readAt (point p w (pick K l))

theorem read_point (p : Channel n) (w : Fin n → Fin n) (x v : Fin n → K) (k : Fin n) :
    readAt (point p w x) (column k v) =
      if k = p.val.1 then 0 else if k = p.val.2 then ∑ i, v i*x i else v (w k) := by
  rw [read_column]
  split_ifs with h k'
  · simp [point,h]
  · simp [point,k',Ne.symm p.property]
  · simp [point,h,k',pick]

theorem read_rest (p : Channel n) (w : Fin n → Fin n) (x : Fin n → K) (s : SigmaN n) :
    readAt (point p w x) (∏ l ∈ univ.erase p.val.1, column l (rowSign K s)) =
      (∑ i, rowSign K s i * x i) * (∏ j ∈ rest p.val.1 p.val.2, rowSign K s (w j)) := by
  have hm : p.val.2 ∈ univ.erase p.val.1 := mem_erase.mpr ⟨Ne.symm p.property,mem_univ _⟩
  rw [read_prod,← mul_prod_erase _ _ hm,read_point,ite_eq_right (Ne.symm p.property),ite_eq_left rfl]
  congr 1
  have he : (univ.erase p.val.1).erase p.val.2 = rest p.val.1 p.val.2 := by
    ext i
    simp [rest,and_comm]
  rw [he]
  apply prod_congr rfl
  intro j hj
  simp [rest] at hj
  simp [read_point,hj]

theorem read_missing (p : Channel n) (w : Fin n → Fin n) (x : Fin n → K) (s : SigmaN n)
    (j : Fin n) (hj : j ≠ p.val.1) :
    readAt (point p w x) (∏ l ∈ univ.erase j, column l (rowSign K s)) = 0 := by
  rw [read_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ _⟩) (by simp [read_point])

theorem pol_move (p : Channel n) (w : Fin n → Fin n) (i l : Fin n) (s : SigmaN n)
    (j k : Fin n) (v : Fin n → K) :
    polarization K p w i l (moveSlot s j k v) =
      if j = p.val.1 ∧ k = p.val.2 then
        (∏ t ∈ rest p.val.1 p.val.2, rowSign K s (w t)) *
        (rowSign K s i*v l+rowSign K s l*v i) else 0 := by
  simp only [polarization,LinearMap.sub_apply,moveSlot,read_mul]
  by_cases hj : j = p.val.1
  · subst j
    simp only [read_rest,read_point]
    by_cases hk : k = p.val.1
    · simp [hk,p.property]
    by_cases hk' : k = p.val.2
    · simp [hk',Ne.symm p.property,Pi.add_apply,mul_add,sum_add_distrib,pick]
      ring
    · simp [hk,hk',Pi.add_apply,mul_add,sum_add_distrib,pick]
      ring
  · simp [read_missing p w _ s j hj,hj]

theorem pol_read (p : Channel n) (w : Fin n → Fin n) (i l : Fin n) (b : Slots K n) :
    polarization K p w i l (derivative K n b) =
      displaced K p.val.1 p.val.2 (b.2 p) w i l := by
  simp only [derivative,coe_mk,AddHom.coe_mk,within,map_add,map_sum,pol_move]
  have h (j : Fin n) : ¬(j = p.val.1 ∧ j = p.val.2) :=
    fun he => p.property (he.1.symm.trans he.2)
  have e (q : Channel n) : q.val.1 = p.val.1 ∧ q.val.2 = p.val.2 ↔ q = p :=
    ⟨fun he => Subtype.ext (Prod.ext he.1 he.2),by rintro rfl; simp⟩
  simp only [ite_eq_right (h _),sum_const_zero,zero_add,e]
  rw [sum_eq_single p]
  · simp [displaced,quad]
  · intro q _ hq
    simp [hq]
  · simp

def word (K : Type*) [Field K] (w : Fin n → Fin n) : Poly K n := ∏ j, X (w j,j)

theorem move_expand (s : SigmaN n) (b : Board K n) (j : Fin n) :
    moveSlot s j j (fun i => rowSign K s i * b j i) =
      ∑ w : Fin n → Fin n, ((∏ l, rowSign K s (w l))*b j (w j)) • word K w := by
  let v := fun l i => rowSign K s i * (if l = j then b j i else 1)
  have he : moveSlot s j j (fun i => rowSign K s i * b j i) = ∏ l, column l (v l) := by
    rw [← mul_prod_erase _ _ (mem_univ j)]
    unfold moveSlot
    congr 1
    · simp [v]
    apply prod_congr rfl
    intro l hl
    simp [v,(mem_erase.mp hl).1]
  rw [he]
  simp only [column,Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  rw [Finset.prod_smul]
  simp only [v,prod_mul_distrib,word]
  simp

theorem center_expand (b : SigmaN n → Board K n) :
    (∑ s, within s (b s)) = ∑ w, core K n b w • word K w := by
  simp only [within,move_expand]
  rw [sum_comm]
  have he (j : Fin n) :
      (∑ s, ∑ w, ((∏ l, rowSign K s (w l))*b s j (w j)) • word K w) =
      ∑ w, ∑ s, ((∏ l, rowSign K s (w l))*b s j (w j)) • word K w := sum_comm
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_comm]
  simp only [core,coe_mk,AddHom.coe_mk,reading,mul_sum,sum_smul]

def wordAt (K : Type*) [Field K] (w : Fin n → Fin n) (g : Cell n) := pick K (w g.2) g.1

theorem word_read (K : Type*) [Field K] (u w : Fin n → Fin n) :
    readAt (wordAt K u) (word K w) = if w = u then 1 else 0 := by
  rw [word,read_prod]
  split
  · subst w
    simp [readAt,wordAt,pick]
  · rename_i h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ j)
    simp [readAt,wordAt,pick,Ne.symm hj]

theorem no_displaced [CharZero K] (hn : 3 ≤ n) (b : Slots K n) (h : derivative K n b = 0) :
    b.2 = 0 := by
  funext p
  apply displaced_injective K hn p.property
  rw [Pi.zero_apply,map_zero]
  funext w i l
  rw [← pol_read p w i l b,h,map_zero]
  rfl

theorem core_only (b : Slots K n) (h : b.2 = 0) :
    derivative K n b = ∑ w, core K n b.1 w • word K w := by
  rw [← center_expand]
  change _ + (∑ p : Channel n, ∑ s, moveSlot s p.val.1 p.val.2 (b.2 p s)) = _
  simp [h,moveSlot,column]

theorem derivative_kernel [CharZero K] (hn : 3 ≤ n) :
    ker (derivative K n) = ker (differential K n) := by
  ext b
  rw [mem_ker,mem_ker,diff_zero hn]
  constructor
  · intro h
    have he := no_displaced hn b h
    refine ⟨?_,he⟩
    rw [core_only b he] at h
    funext w
    simpa [map_sum,map_smul,word_read] using congrArg (readAt (wordAt K w)) h
  · rintro ⟨hz,he⟩
    rw [core_only b he,hz]
    simp

theorem physical_rank (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n) :
    finrank K (range (derivative K n)) = total n - (n-1) := by
  have h := (derivative K n).finrank_range_add_finrank_ker
  rw [derivative_kernel hn,ordered_kernel K hn,slots_dim K hn] at h
  exact Nat.add_right_cancel (h.trans (tangent_count hn).symm)

def oneCol (K : Type*) [Field K] (j : Fin n) (g : Cell n) := pick K j g.2

def transverse (K : Type*) [Field K] (o j : Fin n) : Poly K n :=
  X (o,j) * ∏ i ∈ univ.erase o, ∑ k : Fin n, X (i,k)

theorem trans_read (K : Type*) [Field K] (o j h : Fin n) :
    readAt (oneCol K h) (transverse K o j) = pick K h j := by
  simp [readAt,transverse,oneCol,pick,map_prod]

theorem zero_read (hn : 3 ≤ n) (s : SigmaN n) (v : Fin n → K) (i j h : Fin n) :
    readAt (oneCol K h) (moveSlot s i j v) = 0 := by
  have hs : ∃ t : Fin n, t ≠ i ∧ t ≠ h := by
    by_contra! e
    have hsub : (univ : Finset (Fin n)) ⊆ {i,h} := by
      intro t _
      by_cases hi : t = i
      · simp [hi]
      simp [e t hi]
    have hh := card_le_card hsub
    rw [card_univ,Fintype.card_fin] at hh
    have he := card_insert_le i {h}
    rw [card_singleton] at he
    omega
  obtain ⟨t,hi,ht⟩ := hs
  rw [moveSlot,read_mul,read_prod]
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_erase.mpr ⟨hi,mem_univ _⟩)
  simp [read_column,oneCol,pick,Ne.symm ht]

theorem blind (hn : 3 ≤ n) (b : Slots K n) (h : Fin n) :
    readAt (oneCol K h) (derivative K n b) = 0 := by
  simp [derivative,within,map_sum,zero_read hn]

def augmented (K : Type*) [Field K] (o : Fin n) :
    (Slots K n × (Fin n → K)) →ₗ[K] Poly K n where
  toFun b := derivative K n b.1 + ∑ j, b.2 j • transverse K o j
  map_add' b c := by simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,add_smul,
      sum_add_distrib]; abel
  map_smul' a b := by simp [smul_sum,smul_add,smul_smul]

theorem transverse_read (hn : 3 ≤ n) (o h : Fin n) (b : Slots K n × (Fin n → K)) :
    readAt (oneCol K h) (augmented K o b) = b.2 h := by
  simp [augmented,blind hn,trans_read,pick]

theorem augmented_kernel (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n) (o : Fin n) :
    finrank K (ker (augmented K o)) = (G n+1)*(n-1) := by
  let f : ker (derivative K n) →ₗ[K] (Slots K n × (Fin n → K)) :=
    (LinearMap.inl K _ _).comp (ker (derivative K n)).subtype
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  have he : ker (augmented K o) = range f := by
    ext b
    rw [mem_ker]
    constructor
    · intro hb
      have hz : b.2 = 0 := funext fun h => by rw [← transverse_read hn o h b,hb,map_zero]; rfl
      have hd : derivative K n b.1 = 0 := by simpa [augmented,hz] using hb
      exact ⟨⟨b.1,hd⟩,Prod.ext rfl hz.symm⟩
    · rintro ⟨u,rfl⟩
      have hm : derivative K n u.val = 0 := u.property
      simp [augmented,f,hm]
  rw [he,finrank_range_of_inj hi,derivative_kernel hn,ordered_kernel K hn]

theorem augmented_rank (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n) (o : Fin n) :
    finrank K (range (augmented K o)) = total n + 1 := by
  have hr := (augmented K o).finrank_range_add_finrank_ker
  rw [augmented_kernel K hn,finrank_prod,slots_dim K hn,finrank_pi,Fintype.card_fin] at hr
  have ht := tangent_count hn
  unfold slotNullity at ht
  have := transposed_gain hn
  omega

abbrev LocalSlots (K : Type*) (n : ℕ) := Board K n × (Channel n → Fin n → K)

def includeOne (K : Type*) [Field K] (s : SigmaN n) :
    LocalSlots K n →ₗ[K] Slots K n where
  toFun b := (fun t => if t = s then b.1 else 0,fun p t => if t = s then b.2 p else 0)
  map_add' b c := by
    apply Prod.ext
    · funext t; by_cases h : t = s <;> simp [h]
    · funext p t; by_cases h : t = s <;> simp [h]
  map_smul' a b := by
    apply Prod.ext
    · funext t; by_cases h : t = s <;> simp [h]
    · funext p t; by_cases h : t = s <;> simp [h]

def localDerivative (K : Type*) [Field K] (s : SigmaN n) :=
  (derivative K n).comp (includeOne K s)

def scalarSlot (K : Type*) [Field K] (n : ℕ) :
    ker (traceForm K n) →ₗ[K] LocalSlots K n where
  toFun v := (fun j _ => v.val j,0)
  map_add' x y := by simp; rfl
  map_smul' a x := by simp; rfl

theorem scalar_inj (K : Type*) [Field K] (o : Fin n) : Function.Injective (scalarSlot K n) := by
  intro a b he
  exact Subtype.ext (funext fun j => congrFun (congrFun (congrArg Prod.fst he) j) o)

theorem one_core (s : SigmaN n) (b : LocalSlots K n) (w : Fin n → Fin n) :
    core K n (includeOne K s b).1 w = (∏ j, rowSign K s (w j)) * reading b.1 w := by
  simp only [core,coe_mk,AddHom.coe_mk,includeOne]
  rw [sum_eq_single s]
  · simp
  · intro t _ ht
    simp [ht,reading]
  · simp

theorem local_kernel (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n) (s : SigmaN n) :
    ker (localDerivative K s) = range (scalarSlot K n) := by
  let o : Fin n := ⟨0,by omega⟩
  ext b
  change (includeOne K s b ∈ ker (derivative K n)) ↔ _
  rw [derivative_kernel hn,mem_ker,diff_zero hn]
  constructor
  · rintro ⟨hc,hz⟩
    have hr (w : Fin n → Fin n) : reading b.1 w = 0 := by
      have he := congrFun hc w
      rw [one_core,Pi.zero_apply] at he
      exact (mul_eq_zero.mp he).resolve_left (prod_ne_zero_iff.mpr fun j _ => by
        unfold rowSign; split <;> simp)
    have hp : PairReads b.1 := fun _ _ _ => ⟨fun x => x,fun _ => hr _⟩
    refine ⟨⟨fun j => b.1 j o,by rw [mem_ker,trace_apply]; exact proper_trace hn hp o⟩,
      Prod.ext ?_ ?_⟩
    · exact funext fun j => funext fun i => proper_constant hn hp j o i
    · funext p
      simpa [includeOne,scalarSlot] using (congrFun (congrFun hz p) s).symm
  · rintro ⟨v,rfl⟩
    have ht : ∑ j, v.val j = 0 := by rw [← trace_apply]; exact v.property
    constructor
    · funext w
      rw [one_core]
      simp [reading,scalarSlot,ht]
    · funext p t
      simp [includeOne,scalarSlot]

theorem single_rank (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n) (s : SigmaN n) :
    finrank K (range (localDerivative K s)) = parent n := by
  have hh : finrank K (LocalSlots K n) = n^3 := by
    simp only [LocalSlots,Board,finrank_pi_fintype,finrank_prod,sum_const,card_univ,
      Fintype.card_fin,channels,smul_eq_mul,finrank_self,mul_one]
    have he := Nat.sub_add_cancel (show 1 ≤ n by omega)
    calc
      _ = n * ((n-1)+1) * n := by ring
      _ = n^3 := by rw [he]; ring
  let o : Fin n := ⟨0,by omega⟩
  have h := (localDerivative K s).finrank_range_add_finrank_ker
  rw [local_kernel K hn,finrank_range_of_inj (scalar_inj K o),trace_dim K o,hh] at h
  exact Nat.add_right_cancel (h.trans (parent_count hn).symm)

abbrev ParentSum (K : Type*) [Field K] (n : ℕ) :=
  (s : SigmaN n) → range (localDerivative K s)

def combine (K : Type*) [Field K] (n : ℕ) : ParentSum K n →ₗ[K] Poly K n where
  toFun v := ∑ s, (v s).val
  map_add' a b := by simp [sum_add_distrib]
  map_smul' c a := by simp [smul_sum]

theorem recover_slots (b : Slots K n) :
    ∑ s, includeOne K s (b.1 s,fun p => b.2 p s) = b := by
  apply Prod.ext
  · funext t
    simp [Prod.fst_sum,Finset.sum_apply,includeOne]
  · funext p t
    simp [Prod.snd_sum,Finset.sum_apply,includeOne]

theorem same_image (K : Type*) [Field K] (n : ℕ) :
    range (combine K n) = range (derivative K n) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    apply Submodule.sum_mem
    intro s _
    obtain ⟨b,hb⟩ := (v s).property
    exact ⟨includeOne K s b,hb⟩
  · rintro _ ⟨b,rfl⟩
    refine ⟨fun s => ⟨_,(b.1 s,fun p => b.2 p s),rfl⟩,?_⟩
    exact (map_sum (derivative K n) (fun s =>
      includeOne K s (b.1 s,fun p => b.2 p s)) univ).symm.trans
        (congrArg (derivative K n) (recover_slots b))

theorem direct_sum_dim (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n) :
    finrank K (ParentSum K n) = total n := by
  simp only [ParentSum,finrank_pi_fintype,single_rank K hn,sum_const,card_univ,
    sigmaCard n (by omega),smul_eq_mul]
  rfl

theorem combine_kernel (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n) :
    finrank K (ker (combine K n)) = n-1 := by
  have h := (combine K n).finrank_range_add_finrank_ker
  rw [same_image,physical_rank K hn,direct_sum_dim K hn] at h
  have ht := transposed_gain hn
  unfold tangent at ht
  omega

end Physical

namespace Scaling
variable {K : Type*} [Field K] {n u : ℕ}

def wordMap (K : Type*) [Field K] (w : Fin n → Fin u) :
    (Fin n → Fin u → K) →ₗ[K] (Equiv.Perm (Fin n) → K) where
  toFun b σ := ∑ j, b j (w (σ j))
  map_add' b c := by funext σ; simp [sum_add_distrib]
  map_smul' a b := by funext σ; simp [mul_sum]

def rowGauge (K : Type*) [Field K] (w : Fin n → Fin u) (c : Fin u) :
    ker (traceForm K n) × ker (ev K c) →ₗ[K] (Fin n → Fin u → K) where
  toFun t j i := t.1.val j + t.2.val i - t.2.val (w j)
  map_add' a b := by funext j i; simp; abel
  map_smul' a b := by funext j i; simp; ring

theorem rowGauge_inj (K : Type*) [Field K] (w : Fin n → Fin u) (o : Fin n) (c : Fin u) :
    Function.Injective (rowGauge K w c) := by
  intro a b he
  have hy (t : ker (traceForm K n) × ker (ev K c)) (i : Fin u) :
      rowGauge K w c t o i - rowGauge K w c t o c = t.2.val i := by
    have h : t.2.val c = 0 := t.2.property
    simp [rowGauge,h]
  apply Prod.ext
  · exact Subtype.ext (funext fun j => by
      simpa [rowGauge] using congrFun (congrFun he j) (w j))
  · exact Subtype.ext (funext fun i => by rw [← hy a,he,hy])

theorem word_ker (K : Type*) [Field K] (w : Fin n → Fin u)
    (hw : Function.Surjective w) (o : Fin n) (c : Fin u) :
    ker (wordMap K w) = range (rowGauge K w c) := by
  ext b
  rw [mem_ker]
  constructor
  · intro he
    let a : Board K n := fun j i => b j (w i)
    have ht : TopReads a := fun σ => congrFun he σ
    have hx : (fun j => b j (w j)) ∈ ker (traceForm K n) := by
      rw [mem_ker,trace_apply]
      exact top_trace ht
    have hy : (fun i => b o i - b o c) ∈ ker (ev K c) := sub_self _
    refine ⟨(⟨_,hx⟩,⟨_,hy⟩),?_⟩
    funext j i
    obtain ⟨k,rfl⟩ := hw i
    have eq := top_rectangle ht j o j k
    dsimp only [a] at eq
    simp only [rowGauge,coe_mk,AddHom.coe_mk]
    linear_combination eq
  · rintro ⟨v,rfl⟩
    funext σ
    have h : ∑ j, v.1.val j = 0 := by rw [← trace_apply]; exact v.1.property
    simp only [wordMap,rowGauge,coe_mk,AddHom.coe_mk,sum_sub_distrib,sum_add_distrib,h,zero_add]
    rw [Equiv.sum_comp σ (fun i => v.2.val (w i)),sub_self]
    rfl

theorem word_rank (K : Type*) [Field K] (hn : 3 ≤ n) (w : Fin n → Fin u)
    (hw : Function.Surjective w) :
    finrank K (range (wordMap K w)) = 1+(n-1)*(u-1) := by
  let o : Fin n := ⟨0,by omega⟩
  let c := w o
  have hu : 1 ≤ u := Nat.zero_le _ |>.trans_lt c.isLt
  have h := (wordMap K w).finrank_range_add_finrank_ker
  rw [word_ker K w hw o c,finrank_range_of_inj (rowGauge_inj K w o c),finrank_prod,
    trace_dim K o,ev_dim] at h
  simp only [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,finrank_self,mul_one] at h
  have hl := Nat.sub_add_cancel hu
  have hl' := Nat.sub_add_cancel (show 1 ≤ n by omega)
  have ht : n*u = (n-1+1)*(u-1+1) := by rw [hl,hl']
  rw [ht,add_mul,mul_add,one_mul,mul_one] at h
  omega

abbrev Weight (n : ℕ) := Sym (Fin n) n

abbrev Used (b : Weight n) := {i : Fin n // i ∈ b}

def width (b : Weight n) := Fintype.card (Used b)

theorem widths_pos (hn : 3 ≤ n) (b : Weight n) : 1 ≤ width b := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨i,hi⟩ := Sym.exists_mem b
    exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩

theorem weights_count (n : ℕ) : Fintype.card (Weight n) = scaleB n := by
  rw [Sym.card_sym_eq_choose,Fintype.card_fin,scaleB,two_mul]

def removeRow (i : Fin n) (k : ℕ) :
    {b : Sym (Fin n) (k+1) // i ∈ b} ≃ Sym (Fin n) k where
  toFun b := b.val.erase i b.property
  invFun a := ⟨Sym.cons i a,Sym.mem_cons_self _ _⟩
  left_inv a := by simp
  right_inv a := by simp

theorem widths_sum (hn : 3 ≤ n) : ∑ b : Weight n, width b = scaleA n := by
  cases n with
  | zero => omega
  | succ k =>
    let e : (Σ b : Weight (k+1), Used b) ≃
        (Σ i : Fin (k+1), {b : Weight (k+1) // i ∈ b}) :=
      ⟨fun x => ⟨x.2.val,x.1,x.2.property⟩,fun y => ⟨y.2.val,y.1,y.2.property⟩,
        fun _ => rfl,fun _ => rfl⟩
    have he := Fintype.card_congr e
    rw [Fintype.card_sigma,Fintype.card_sigma] at he
    unfold width
    rw [he]
    have hc (i : Fin (k+1)) : Fintype.card {b : Weight (k+1) // i ∈ b} =
        (2*(k+1)-2).choose k := by
      rw [Fintype.card_congr (removeRow i k),Sym.card_sym_eq_choose,Fintype.card_fin,
        show k+1+k-1 = 2*(k+1)-2 by omega]
    simp only [hc,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,scaleA,Nat.add_sub_cancel]

theorem scale_count (hn : 3 ≤ n) :
    (∑ b : Weight n, (1+(n-1)*(width b-1))) + (∑ _ : Channel n, scaleA n) = scaleSpan n :=
  scaling_sum hn width (widths_pos hn) (weights_count n) (widths_sum hn)

def symBlock (K : Type*) [Field K] (k : ℕ) :
    (Sym (Fin (k+3)) (k+2) → Fin (k+3) → K) →ₗ[K]
    (Sym (Fin (k+3)) (k+1) → Fin (k+3) → Fin (k+3) → K) where
  toFun a b i j := a (Sym.cons i b) j + a (Sym.cons j b) i
  map_add' a a' := by funext b i j; simp; abel
  map_smul' c a := by funext b i j; simp [mul_add]

theorem sym_inj (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    Function.Injective (symBlock K k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  funext b i
  obtain ⟨j,v,rfl⟩ := Sym.exists_eq_cons_of_succ b
  obtain ⟨l,w,rfl⟩ := Sym.exists_eq_cons_of_succ v
  let t := fun x y z => a (Sym.cons x (Sym.cons y w)) z
  have ht : t = 0 := by
    apply scaling_injective t
    · intro x y z
      unfold t
      rw [Sym.cons_swap]
    · intro x y z
      unfold t
      rw [Sym.cons_swap x y,Sym.cons_swap x z]
      exact congrFun (congrFun (congrFun ha (Sym.cons x w)) y) z
  exact congrFun (congrFun (congrFun ht j) l) i

theorem sym_rank (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    finrank K (range (symBlock K k)) = scaleA (k+3) := by
  rw [finrank_range_of_inj (sym_inj K k)]
  simp only [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,finrank_self,
    mul_one,Sym.card_sym_eq_choose,scaleA]
  rw [show k+3+(k+2)-1 = 2*(k+3)-2 by omega,show k+3-1 = k+2 by omega,mul_comm]

def orderWord (b : Weight n) (j : Fin n) : Fin (width b) :=
  Fintype.equivFin (Used b) (b.attach.val.toList.get (Fin.cast (by rw [Multiset.length_toList,b.attach.property]) j))

theorem order_surjective (b : Weight n) : Function.Surjective (orderWord b) := by
  intro i
  obtain ⟨x,rfl⟩ := (Fintype.equivFin (Used b)).surjective i
  have hm : x ∈ b.attach.val.toList := by
    rw [Multiset.mem_toList]
    exact Sym.mem_attach b x
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hm
  refine ⟨Fin.cast (by rw [Multiset.length_toList,b.attach.property]) j,?_⟩
  exact congrArg (Fintype.equivFin (Used b)) hj

abbrev SplitImages (K : Type*) [Field K] (k : ℕ) :=
  ((b : Weight (k+3)) → range (wordMap K (orderWord b))) ×
    (Channel (k+3) → range (symBlock K k))

theorem scaled_block_rank (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    finrank K (SplitImages K k) = scaleSpan (k+3) := by
  have hn : 3 ≤ k+3 := by omega
  have h (b : Weight (k+3)) := word_rank K hn (orderWord b) (order_surjective b)
  rw [← scale_count hn]
  simp only [SplitImages,finrank_prod,finrank_pi_fintype,h,sym_rank]

end Scaling
end Tangent
end PermR90P5Border
