module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Common physical coordinates and two graded copies of the polynomial space. -/
@[expose] public section
noncomputable section
namespace PermExit1

universe u v

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Idx (n : ℕ) := Cell n →₀ ℕ
abbrev Poly (K : Type u) [Field K] (n : ℕ) := MvPolynomial (Cell n) K
abbrev Parent (K : Type u) (n : ℕ) := Fin n → Cell n → K

structure Table (K : Type u) (n m : ℕ) where
  w : Fin m → K
  L : Fin m → Parent K n

def G (n : ℕ) := 2 ^ (n - 1)
abbrev Cbin := Nat.choose

abbrev Sub (I : Type v) (j : ℕ) := {S : Finset I // S.card = j}

variable (K : Type u) [Field K] (n j : ℕ)

abbrev Hom := ↥(MvPolynomial.homogeneousSubmodule (Cell n) K j)

/-- Symbols of constant-coefficient operators. The action is defined separately. -/
def opSpace : Submodule K (Poly K n) := MvPolynomial.homogeneousSubmodule (Cell n) K j
abbrev Op := ↥(opSpace K n j)

instance homFinite : Module.Finite K (Hom K n j) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg _ _ _)

instance opFinite : Module.Finite K (Op K n j) := homFinite K n j

def projectTable {K : Type u} {n m : ℕ} (T : Table K n m) := (T.w, T.L)

inductive ArmW where
  | minus
  | plus

inductive ArmT where
  | ordArm
  | tagArm

structure IndexOrder (ι : Type v) where
  m : ℕ
  enum : Fin m ≃ ι

section Relabel
variable {ι : Type v} [DecidableEq ι] (e : IndexOrder ι)

def IndexOrder.before (t : Fin e.m) := (Finset.univ.filter (· < t)).image e.enum

def IndexOrder.induced (E : Finset ι) := Finset.univ.filter (fun a => e.enum a ∈ E)

theorem relabel {K : Type u} {n : ℕ} (L : ι → Parent K n) {A : ι → Type*}
    (x : ∀ i, A i) (E : Finset ι) (t : Fin e.m) :
    ((e.induced E).filter (· < t)).image e.enum = e.before t ∩ E ∧
    ((fun a => L (e.enum a)) t, (fun a => x (e.enum a)) t) = (L (e.enum t), x (e.enum t)) := by
  refine ⟨?_, rfl⟩
  ext y
  simp only [IndexOrder.induced, IndexOrder.before, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · rintro ⟨a, ⟨ha, h⟩, rfl⟩
    exact ⟨⟨a, h, rfl⟩, ha⟩
  · rintro ⟨⟨a, h, rfl⟩, ha⟩
    exact ⟨a, ⟨ha, h⟩, rfl⟩

end Relabel

open Finset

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

end PermExit1
