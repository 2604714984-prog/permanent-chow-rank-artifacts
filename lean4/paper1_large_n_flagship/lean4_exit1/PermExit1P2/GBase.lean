module

public import PermExit1.F1
public import PermExit1P2.TallMultiply
public import PermExit1P2.TinyWindow

@[expose] public section
noncomputable section
namespace Perm86.P2.Ground
open Finset Module Submodule
universe u
variable {K : Type u} [Field K] {n j s k : ℕ}

def afterTwo (a : Layer K n k) (s : ℕ) : Layer K n (s+2) →ₗ[K] Layer K n (s+k+2) where
  toFun y S := PermExit1.sqMul (PermExit1.embedLayer a) (PermExit1.embedLayer y) S.val
  map_add' _ _ := by funext S; simp
  map_smul' _ _ := by funext S; simp

theorem afterTwo_apply (a : Layer K n k) (x : Layer K n 2) (y : Layer K n s) :
    afterTwo a s (PermExit1.layerMul y x) = PermExit1.layerMul (PermExit1.layerMul y a) x := by
  funext S
  change PermExit1.sqMul _ (PermExit1.embedLayer _) S.val =
    PermExit1.sqMul (PermExit1.embedLayer _) _ S.val
  rw [PermExit1.embedLayer_layerMul,PermExit1.embedLayer_layerMul,← PermExit1.sqMul_assoc,
      PermExit1.sqMul_comm (PermExit1.embedLayer a)]

def mult (K : Type u) [Field K] (n k s : ℕ) :
    Layer K n k →ₗ[K] Layer K n s →ₗ[K] Layer K n (s+k) := PermExit1.layerMul.flip

theorem comm (a : Layer K n k) (J : Space K n 2) (Y : Space K n s) :
    map₂ (mult K n 2 (s+k)) J (Y.map (mult K n k s a)) =
      (map₂ (mult K n 2 s) J Y).map (afterTwo a s) := by
  apply le_antisymm
  · apply map₂_le.mpr
    rintro x hx _ ⟨y,hy,rfl⟩
    exact ⟨_,apply_mem_map₂ (mult K n 2 s) hx hy,afterTwo_apply a x y⟩
  · apply map_le_iff_le_comap.mpr
    apply map₂_le.mpr
    intro x hx y hy
    rw [mem_comap]
    change afterTwo a s (PermExit1.layerMul y x) ∈ _
    rw [afterTwo_apply]
    exact apply_mem_map₂ (mult K n 2 (s+k)) hx (show mult K n k s a y ∈ Y.map _ from ⟨y,hy,rfl⟩)

def bridge (K : Type u) [Field K] [CharZero K] (n : ℕ) : P2BridgeInterface K n where
  phi L j := if h : j ≤ n then PermExit1.Phi L j h else ⊥
  outer := PermExit1.outer
  quad := PermExit1.J_i
  mul := mult K n
  post _ s a := afterTwo a s
  commute _ _ := comm

variable [CharZero K]

theorem coefficients (K : Type u) [Field K] [CharZero K] (n j : ℕ) :
    Tiny.coefficients (bridge K n) j := by
  intro x y
  funext S
  change PermExit1.sqMul (PermExit1.embedLayer y) (PermExit1.embedLayer x) S.val = _
  rw [PermExit1.sqMul_comm,PermExit1.sqMul_singleton _ _ (PermExit1.embedLayer_ne x)]
  apply sum_congr rfl
  intro i hi
  rw [dite_eq_left hi]
  have b := PermExit1.embedLayer_sub x (⟨{i},card_singleton i⟩ : Word n 1)
  have c := PermExit1.embedLayer_sub y (Lex.strip S i hi)
  exact congrArg₂ (· * ·) b c

end Perm86.P2.Ground
