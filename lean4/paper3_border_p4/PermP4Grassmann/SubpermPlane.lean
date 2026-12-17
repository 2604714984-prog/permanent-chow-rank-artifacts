module

public import PermP4Grassmann.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! We use Hessian coordinates for quadratics. The column at y is the
first derivative in y. This realizes Sym² in the symmetric matrices. -/
@[expose] public section
noncomputable section
namespace PermP4Grassmann
open Finset Module LinearMap

abbrev Two (n : ℕ) := {s : Finset (Fin n) // s.card = 2}
abbrev Board (n : ℕ) := Two n × Two n
abbrev Quad (K : Type*) (n : ℕ) := Pair n → K

variable {n : ℕ} {K : Type*} [Field K]

def rows (x : Pair n) : Finset (Fin n) := {x.1.1, x.2.1}
def cols (x : Pair n) : Finset (Fin n) := {x.1.2, x.2.2}

/-- Hessian of the two-monomial subpermanent on the indicated board. -/
def tile (K : Type*) [Field K] (b : Board n) (x : Pair n) : K :=
  if rows x = b.1.val ∧ cols x = b.2.val then 1 else 0

def W₂ (K : Type*) [Field K] (n : ℕ) : Submodule K (Quad K n) :=
  Submodule.span K (Set.range (tile K (n := n)))

def SymSq (U : Submodule K (Cell n → K)) : Submodule K (Quad K n) where
  carrier := {q | (∀ x y, q (x,y) = q (y,x)) ∧ ∀ y, (fun x => q (x,y)) ∈ U}
  add_mem' := by
    rintro q r ⟨sq,cq⟩ ⟨sr,cr⟩
    exact ⟨fun x y => congrArg₂ (· + ·) (sq x y) (sr x y), fun y => U.add_mem (cq y) (cr y)⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => U.zero_mem⟩
  smul_mem' := by
    rintro c q ⟨sq,cq⟩
    exact ⟨fun x y => congrArg (c * ·) (sq x y), fun y => U.smul_mem c (cq y)⟩

theorem w_same {q : Quad K n} (hq : q ∈ W₂ K n) {x y : Pair n}
    (hr : rows x = rows y) (hc : cols x = cols y) : q x = q y := by
  induction hq using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b,rfl⟩ := hz
    simp only [tile, hr, hc]
  | zero => rfl
  | add _ _ _ _ h g => exact congrArg₂ (· + ·) h g
  | smul c _ _ h => exact congrArg (c * ·) h

theorem w_symm {q : Quad K n} (hq : q ∈ W₂ K n) (x y : Cell n) :
    q (x,y) = q (y,x) :=
  w_same hq (pair_comm ..) (pair_comm ..)

theorem w_zero {q : Quad K n} (hq : q ∈ W₂ K n) (a b : Cell n)
    (h : a.1 = b.1 ∨ a.2 = b.2) : q (a,b) = 0 := by
  induction hq using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨d,rfl⟩ := hz
    apply ite_eq_right
    rintro ⟨hr,hc⟩
    rcases h with h | h
    · have e := d.1.property
      rw [← hr] at e
      simp [rows,h] at e
    · have e := d.2.property
      rw [← hc] at e
      simp [cols,h] at e
  | zero => rfl
  | add _ _ _ _ h g => simp only [Pi.add_apply, h, g, add_zero]
  | smul c _ _ h => simp only [Pi.smul_apply, h, smul_zero]

abbrev Four := Bool × Bool

def corner (a b : Cell n) (t : Four) : Cell n :=
  (if t.1 then b.1 else a.1, if t.2 then b.2 else a.2)

def rho (U : Submodule K (Cell n → K)) (a b : Cell n) : U →ₗ[K] (Four → K) where
  toFun v t := v.val (corner a b t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem corner_eq {q : Quad K n} (hq : q ∈ W₂ K n) (a b : Cell n) (s t : Four) :
    q (corner a b s, corner a b (!t.1,!t.2)) = if s = t then q (a,b) else 0 := by
  rcases s with ⟨u,v⟩
  rcases t with ⟨i,j⟩
  cases u <;> cases v <;> cases i <;> cases j <;>
    simp only [corner, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq, and_self, and_false, false_and, Bool.true_eq_false] <;>
    first | apply w_zero hq; simp
          | apply w_same hq <;> (first | rfl | exact pair_comm ..)

variable {U : Submodule K (Cell n → K)}

/-- The four first derivatives restrict to the four unit vectors, up to
the same nonzero scalar and the permutation of opposite corners. -/
theorem rho_surjective {q : Quad K n} (hq : q ∈ W₂ K n ⊓ SymSq U)
    {a b : Cell n} (hab : q (a,b) ≠ 0) : Function.Surjective (rho U a b) := by
  intro f
  let c (t : Four) : U :=
    ⟨fun x => q (x, corner a b (!t.1,!t.2)), hq.2.2 _⟩
  refine ⟨∑ t : Four, (f t / q (a,b)) • c t, ?_⟩
  rw [map_sum]
  funext s
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  change (∑ t : Four, (f t / q (a,b)) * q (corner a b s, corner a b (!t.1,!t.2))) = f s
  simp [corner_eq hq.1, mul_ite, hab]

theorem four_finrank (K : Type*) [Field K] : finrank K (Four → K) = 4 := by
  simp [finrank_fintype_fun_eq_card, Four]

theorem subperm_plane_three (h : finrank K U ≤ 3) : W₂ K n ⊓ SymSq U = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro q hq
  funext ⟨a,b⟩
  by_contra hn
  have hd := finrank_le_finrank_of_surjective (rho_surjective hq (a := a) (b := b) hn)
  rw [four_finrank] at hd
  omega

theorem rho_detects {a b : Cell n} (hi : Function.Injective (rho U a b))
    {r : Quad K n} (hr : r ∈ W₂ K n ⊓ SymSq U) (hz : r (a,b) = 0) : r = 0 := by
  have lift (y : Cell n) (hy : ∀ t, r (corner a b t,y) = 0) (x : Cell n) : r (x,y) = 0 := by
    let v : U := ⟨fun z => r (z,y), hr.2.2 y⟩
    have e : v = 0 := hi (by rw [map_zero]; exact funext hy)
    exact congrArg (fun w : U => w.val x) e
  funext ⟨x,y⟩
  apply lift y _ x
  intro t
  rw [hr.2.1]
  apply lift _ _ y
  intro s
  have e := corner_eq hr.1 a b s (!t.1,!t.2)
  simpa [hz] using e

theorem subperm_plane_four (h : finrank K U = 4) :
    finrank K (W₂ K n ⊓ SymSq U : Submodule K (Quad K n)) ≤ 1 := by
  by_cases h0 : W₂ K n ⊓ SymSq U = ⊥
  · rw [h0, finrank_bot]; decide
  have : ∃ q ∈ W₂ K n ⊓ SymSq U, q ≠ (0 : Quad K n) := by
    by_contra! H
    exact h0 ((Submodule.eq_bot_iff _).mpr H)
  obtain ⟨q,hq,hn⟩ := this
  obtain ⟨⟨a,b⟩,hab⟩ := Function.ne_iff.mp hn
  change q (a,b) ≠ 0 at hab
  have hi := (injective_iff_surjective_of_finrank_eq_finrank
    (h.trans (four_finrank K).symm)).mpr (rho_surjective hq hab)
  apply finrank_le_one (⟨q,hq⟩ : ↥(W₂ K n ⊓ SymSq U : Submodule K (Quad K n)))
  intro r
  refine ⟨r.val (a,b) / q (a,b), ?_⟩
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply rho_detects hi
  · exact (W₂ K n ⊓ SymSq U).sub_mem ((W₂ K n ⊓ SymSq U).smul_mem _ hq) r.property
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hab)

end PermP4Grassmann
