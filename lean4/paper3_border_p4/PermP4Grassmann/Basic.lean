module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Perm

/-! Coefficient-space definitions. The ambient space contains all polynomials.
The rank loci are parametrized by actual weighted tables of linear forms. -/
@[expose] public section
noncomputable section
namespace PermP4Grassmann
open MvPolynomial

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Pair (n : ℕ) := Cell n × Cell n
abbrev Poly (K : Type*) [CommRing K] (n : ℕ) := MvPolynomial (Cell n) K
abbrev Parent (K : Type*) (n : ℕ) := Fin n → Cell n → K

structure Table (K : Type*) (n m : ℕ) where
  w : Fin m → K
  L : Fin m → Parent K n

section Ring
variable {K L : Type*} [CommRing K] [CommRing L] {n m : ℕ}

def target (K : Type*) [CommRing K] (n : ℕ) : Poly K n :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, X (i, σ i)

def linear (v : Cell n → K) : Poly K n := ∑ g, C (v g) * X g

def term (p : Parent K n) : Poly K n := ∏ j, linear (p j)

def tableValue (T : Table K n m) : Poly K n := ∑ i, C (T.w i) * term (T.L i)

def columnTable (T : Table K n m) : Prop :=
  ∀ i j g, g.2 ≠ j → T.L i j g = 0

def extendTable (φ : K →+* L) (T : Table K n m) : Table L n m :=
  ⟨fun i => φ (T.w i), fun i j g => φ (T.L i j g)⟩

theorem extend_value (φ : K →+* L) (T : Table K n m) :
    tableValue (extendTable φ T) = MvPolynomial.map φ (tableValue T) := by
  simp only [tableValue, term, linear, extendTable, map_sum, map_mul, map_prod, map_X, map_C]

theorem extend_target (φ : K →+* L) (n : ℕ) :
    MvPolynomial.map φ (target K n) = target L n := by
  simp [target, map_prod]
end Ring

variable {K L : Type*} [Field K] [Field L] {n m : ℕ}
def exactLocus (K : Type*) [Field K] (n m : ℕ) (columns : Bool) : Set (Poly K n) :=
  {x | ∃ r ≤ m, ∃ T : Table K n r, (columns = true → columnTable T) ∧ tableValue T = x}

inductive Test {K U : Type*} [Field K] [AddCommGroup U] [Module K U] : (U → K) → Prop
  | const (c : K) : Test (fun _ => c)
  | coord (L : U →ₗ[K] K) : Test (fun x => L x)
  | add {p q} : Test p → Test q → Test (fun x => p x + q x)
  | mul {p q} : Test p → Test q → Test (fun x => p x * q x)

section Closure
variable {U : Type*} [AddCommGroup U] [Module K U]

def zcl (K : Type*) [Field K] {U : Type*} [AddCommGroup U] [Module K U] (S : Set U) : Set U :=
  {x | ∀ p : U → K, Test p → (∀ y ∈ S, p y = 0) → p x = 0}

theorem subset_closed (S : Set U) : S ⊆ zcl K S := fun _ hx _ _ h => h _ hx

theorem closure_mono {S T : Set U} (h : S ⊆ T) : zcl K S ⊆ zcl K T :=
  fun _ hx p hp hv => hx p hp (fun y hy => hv y (h hy))
end Closure

def Ordinary (K : Type*) [Field K] (n m : ℕ) :=
  target K n ∈ exactLocus K n m false

def Border (L : Type*) [Field L] (n m : ℕ) :=
  target L n ∈ zcl L (exactLocus L n m false)

def ColumnBorder (L : Type*) [Field L] (n m : ℕ) :=
  target L n ∈ zcl L (exactLocus L n m true)

def ColumnOrdinary (K : Type*) [Field K] (n m : ℕ) :=
  target K n ∈ exactLocus K n m true

def AtRank (P : ℕ → Prop) (r : ℕ) := P r ∧ ∀ k, P k → r ≤ k

theorem locus_mono {r : ℕ} (h : r ≤ m) {b : Bool} :
    exactLocus K n r b ⊆ exactLocus K n m b := by
  rintro _ ⟨k,hk,t,hc,ht⟩
  exact ⟨k,hk.trans h,t,hc,ht⟩

theorem column_embedding : exactLocus K n m true ⊆ exactLocus K n m false := by
  rintro _ ⟨k,hk,t,_,ht⟩
  exact ⟨k,hk,t,by simp,ht⟩

theorem tensor_border (h : ColumnBorder L n m) : Border L n m :=
  closure_mono column_embedding h

theorem ordinary_border (h : Ordinary K n m) : Border K n m := subset_closed _ h

theorem border_mono {r : ℕ} (h : r ≤ m) (hr : Border L n r) : Border L n m :=
  closure_mono (locus_mono h) hr

theorem scalar_extension (φ : K →+* L) (h : Ordinary K n m) : Ordinary L n m := by
  obtain ⟨r,hr,T,_,ht⟩ := h
  exact ⟨r,hr,extendTable φ T,by simp,by rw [extend_value,ht,extend_target]⟩

end PermP4Grassmann
