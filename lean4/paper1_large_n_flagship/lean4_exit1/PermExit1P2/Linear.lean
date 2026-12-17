module

public import PermExit1P2.Scales
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

open Module Submodule
universe u
variable {K : Type u} [Field K] {n s : ℕ}
abbrev Parent (K : Type u) (n : ℕ) := Fin n → Fin n × Fin n → K
abbrev Word (n s : ℕ) := {S : Finset (Fin n) // S.card = s}
abbrev Layer (K : Type u) (n s : ℕ) := Word n s → K
abbrev Space (K : Type u) [Field K] (n s : ℕ) := Submodule K (Layer K n s)

def dim {V : Type u} [AddCommGroup V] [Module K V] (Y : Submodule K V) : ℝ := finrank K Y
def density (Y : Space K n s) : ℝ := dim Y / n.choose s

section Increment
variable {V W : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K W] in
theorem rankOfMap (f : V →ₗ[K] W) (Y : Submodule K V) :
    dim (Y.map f) + dim (Y ⊓ LinearMap.ker f) = dim Y := by
  have h := (f.domRestrict Y).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have e := (Submodule.equivMapOfInjective Y.subtype Y.subtype_injective
    ((LinearMap.ker f).comap Y.subtype)).finrank_eq
  rw [map_comap_subtype] at e
  rw [e] at h
  unfold dim
  exact_mod_cast h

theorem incrementRank (f : V →ₗ[K] W) (Y : Submodule K V) (E : Submodule K W) :
    dim (Y.map f ⊔ E) - dim E = dim Y - dim (Y ⊓ E.comap f) := by
  have h : dim (Y.map f ⊔ E) + dim (Y.map f ⊓ E) = dim (Y.map f) + dim E := by
    unfold dim
    exact_mod_cast finrank_sup_add_finrank_inf_eq (Y.map f) E
  rw [map_inf_eq_map_inf_comap] at h
  have a := rankOfMap f Y
  have b := rankOfMap f (Y ⊓ E.comap f)
  have sub : LinearMap.ker f ≤ E.comap f := fun x hx => by
    rw [mem_comap, LinearMap.mem_ker.mp hx]
    exact zero_mem _
  rw [inf_assoc,inf_eq_right.mpr sub] at b
  linarith

theorem dim_mono {Y U : Submodule K V} (h : U ≤ Y) : dim U ≤ dim Y := by
  unfold dim
  exact_mod_cast finrank_mono h

theorem existsMaxPair (Y : Submodule K V) (g : Submodule K V → Submodule K W)
    (a b : ℝ) :
    ∃ X ≤ Y, ∀ U ≤ Y, a*dim U - b*dim (g U) ≤ a*dim X - b*dim (g X) := by
  classical
  let F : Submodule K V → ℕ × ℕ := fun U => (finrank K U, finrank K (g U))
  have h : (F '' Set.Iic Y).Finite :=
    ((Set.finite_Iic (finrank K V)).prod (Set.finite_Iic (finrank K W))).subset (by
      rintro _ ⟨U,_,rfl⟩
      exact ⟨finrank_le U, finrank_le (g U)⟩)
  obtain ⟨p,hp,hh⟩ := h.toFinset.exists_max_image
    (fun w => a*w.1-b*w.2) ⟨F Y, h.mem_toFinset.mpr ⟨Y,Set.mem_Iic.mpr le_rfl,rfl⟩⟩
  obtain ⟨X,hX,rfl⟩ := h.mem_toFinset.mp hp
  exact ⟨X,hX,fun U hU => hh (F U) (h.mem_toFinset.mpr ⟨U,hU,rfl⟩)⟩

end Increment

/-- 上游提供同一平方零代数的齐次乘法与前后相乘的交换等式。 -/
structure P2BridgeInterface (K : Type u) [Field K] [CharZero K] (n : ℕ) where
  phi : Parent K n → ∀ s, Space K n s
  outer : Parent K n → ∀ s, s ≤ n → Space K n s
  quad : Parent K n → 2 ≤ n → Space K n 2
  mul : ∀ k s, Layer K n k →ₗ[K] Layer K n s →ₗ[K] Layer K n (s+k)
  post : ∀ k s, Layer K n k → Layer K n (s+2) →ₗ[K] Layer K n (s+k+2)
  commute : ∀ k s a (J : Space K n 2) (Y : Space K n s),
    map₂ (mul 2 (s+k)) J (Y.map (mul k s a)) = (map₂ (mul 2 s) J Y).map (post k s a)

variable [CharZero K] {L : Parent K n} {n2 : 2 ≤ n} {I : P2BridgeInterface K n}

def headOffset (n : ℕ) := ⌈4*power n 3 4⌉₊
def aligned (n e j : ℕ) := n/2 ≤ j+headOffset n ∧ j%2 = e%2

structure LocalInput (I : P2BridgeInterface K n) (L : Parent K n) (_n2 : 2 ≤ n) : Type u where
  nz : ∀ i, L i ≠ 0
  endpoints : Fin 2 → ℕ
  complement : endpoints 0+endpoints 1 = n
  near : ∀ a, |(endpoints a:ℤ)-↑(n/2:ℕ)| ≤ 1
  heads : Fin 2 → ℕ
  least : ∀ a, IsLeast {j | aligned n (endpoints a) j} (heads a)
  legal : ∀ a, 2 ≤ heads a ∧ heads a+4 ≤ endpoints a
  s : ℕ
  valid : s+2 ≤ n ∧ window n s
  Y_in : Space K n s

theorem LocalInput.head_le (A : LocalInput I L n2) (a : Fin 2) : A.heads a ≤ n := by
  have h := (A.legal a).2
  have e := A.complement
  have : a = 0 ∨ a = 1 := by omega
  rcases this with rfl|rfl <;> omega

def LocalInput.B (A : LocalInput I L n2) :=
  ∑ a, let O := I.outer L (A.heads a) (A.head_le a)
       (dim (I.phi L (A.heads a) ⊓ O)+dim O)/(2*(n.choose (A.heads a):ℝ))

def LocalInput.J (_A : LocalInput I L n2) := I.quad L n2
def LocalInput.X (_A : LocalInput I L n2) := I.phi L 1
def LocalInput.image (A : LocalInput I L n2) {j : ℕ} (Y : Space K n j) :=
  map₂ (I.mul 2 j) A.J Y
def LocalInput.score (A : LocalInput I L n2) (η : ℝ) (Y : Space K n A.s) :=
  (1+η)*density Y-density (A.image Y)
