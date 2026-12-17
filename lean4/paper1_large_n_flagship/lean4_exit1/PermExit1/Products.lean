module

public import PermExit1.SharedCore

/-!
Physical products and their exact coefficient table. The sign filter is proved over the
original field by pairing words missing a row, including the distinguished first row.
-/
@[expose] public section
noncomputable section
namespace PermExit1

open Finset MvPolynomial

universe u v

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
  PermExit1.eval w L = target K n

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
  have hc (α : Idx n) : (PermExit1.eval w L).val.coeff α =
      ∑ i, w i * (∑ f : Fin n → Cell n with counts f = α, ∏ t, L i t (f t)) := by
    simp only [PermExit1.eval, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      coeff_sum, coeff_smul, smul_eq_mul, coeff_term]
  constructor
  · intro h α _
    rw [← hc, show PermExit1.eval w L = target K n from h, coeff_target]
  · intro h
    apply Subtype.ext
    apply MvPolynomial.ext
    intro α
    by_cases ha : α.degree = n
    · rw [hc, coeff_target, h α ha]
    · rw [IsHomogeneous.coeff_eq_zero (PermExit1.eval w L).property ha,
        IsHomogeneous.coeff_eq_zero (target K n).property ha]

theorem nonzeroProduct (L : Parent K n) :
    term L ≠ 0 ↔ ∀ t, L t ≠ 0 := by
  simp only [ne_eq, ← Subtype.coe_inj, term_apply, ZeroMemClass.coe_zero,
    prod_ne_zero_iff, mem_univ, forall_const]
  simp

/-- Delete exactly the vanishing summands. Subtype restriction transports both arrays
along the same inclusion and inherits any given order on the parent set. -/
theorem delete_zero (w : ι → K) (L : ι → Parent K n) :
    ∃ S : Finset ι, (∀ i, i ∈ S ↔ w i ≠ 0 ∧ ∀ t, L i t ≠ 0) ∧
      PermExit1.eval (fun i : S => w i) (fun i : S => L i) = PermExit1.eval w L := by
  classical
  let S := univ.filter fun i => w i ≠ 0 ∧ ∀ t, L i t ≠ 0
  have hS (i : ι) : i ∈ S ↔ w i ≠ 0 ∧ ∀ t, L i t ≠ 0 := by simp [S]
  refine ⟨S, hS, ?_⟩
  unfold PermExit1.eval
  rw [← sum_subtype S (fun i => Iff.rfl) (fun i => w i • term (L i))]
  refine sum_subset (subset_univ S) fun i _ hi => ?_
  rw [hS, ← nonzeroProduct] at hi
  by_cases hw : w i = 0
  · rw [hw, zero_smul]
  · rw [show term (L i) = 0 from by_contra fun h => hi ⟨hw, h⟩, smul_zero]

/-- Compress a table in the specified enumeration, preserving all strict predecessors. -/
theorem delete_zero_order {m : ℕ} (w : ι → K) (L : ι → Parent K n) (e : Fin m ≃ ι) :
    ∃ (k : ℕ) (u : Fin k ↪o Fin m),
      (∀ i, i ∈ Set.range u ↔ w (e i) ≠ 0 ∧ ∀ t, L (e i) t ≠ 0) ∧
      PermExit1.eval (fun i => w (e (u i))) (fun i => L (e (u i))) = PermExit1.eval w L := by
  obtain ⟨S, hs, he⟩ := delete_zero (fun i => w (e i)) (fun i => L (e i))
  refine ⟨S.card, S.orderEmbOfFin rfl, fun i => ?_, ?_⟩
  · rw [Finset.range_orderEmbOfFin]
    exact hs i
  · exact (Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv
      (fun i => w (e i) • term (L (e i)))).trans
      (he.trans (Equiv.sum_comp e (fun i => w i • term (L i))))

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
  simp only [PermExit1.eval, Submodule.coe_sum, Submodule.coe_smul_of_tower]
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
    (show PermExit1.eval T.w T.L = target K n from ht)
  simpa only [PermExit1.eval, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    coeff_sum, coeff_smul, smul_eq_mul, coeff_term, coeff_target] using h

end PermExit1
