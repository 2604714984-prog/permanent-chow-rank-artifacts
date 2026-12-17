module

public import PermExit1P3.Growth
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
namespace PermExit1P3

open Module
universe u v w

theorem rootDelta {K : Type u} [Field K] {V : Type v} {W : Type w}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Module.Finite K W]
    {n j v b l m : ℕ} (Y : Submodule K V) (product target : Submodule K W)
    (preimageLift : finrank K Y = v+l) (nextLift : finrank K target = b+m)
    (multiplyLift : product ≤ target) :
    (finrank K product : ℝ)/n.choose (j+2) - (finrank K Y : ℝ)/n.choose j ≤
      ((b:ℝ)+m)/n.choose (j+2) - ((v:ℝ)+l)/n.choose j := by
  rw [preimageLift,Nat.cast_add]
  have h := (Submodule.finrank_mono multiplyLift).trans_eq nextLift
  exact sub_le_sub (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)) le_rfl

theorem endpointRoots {n r h d : ℕ} (hr : r+h=n) (hd : d=n.choose r)
    (phi inner outer H : ℕ → ℕ)
    (pair : ∀ j ≤ n, H j + inner j = phi j)
    (complement : ∀ j ≤ n, outer j + phi (n-j) = n.choose j)
    (symm : H h = H r) :
    ((inner r:ℝ)+outer r)/2 + ((inner h:ℝ)+outer h)/2 = (d:ℝ)-H r := by
  have a := complement r (by omega)
  have b := complement h (by omega)
  rw [show n-r=h by omega, ← hd] at a
  rw [show n-h=r by omega, ← Nat.choose_symm_of_eq_add hr.symm, ← hd] at b
  have e : inner r + outer r + (inner h + outer h) + 2*H r = 2*d := by
    have := pair r (by omega)
    have := pair h (by omega)
    omega
  have t : (inner r:ℝ)+outer r+(inner h+ (outer h:ℝ))+2*H r = 2*d := by exact_mod_cast e
  linarith

theorem lowSide {n j v H l phi comp : ℕ} (hj : j ≤ n)
    (height : H+l=phi) (paired : phi+comp ≤ n.choose j+H)
    (complementInjective : phi ≤ comp) (hv : v ≤ H) :
    v+2*l ≤ n.choose j ∧ mu ((v:ℝ)/n.choose j) ≤ 2*mu (((v:ℝ)+l)/n.choose j) := by
  have h : v+2*l ≤ n.choose j := by omega
  have hp : 0 < n.choose j := Nat.choose_pos hj
  have hc : (v:ℝ)+2*l ≤ n.choose j := by exact_mod_cast h
  refine ⟨h,?_⟩
  unfold mu
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply le_min
  · apply le_trans (min_le_left ..)
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) v, Nat.cast_nonneg (α := ℝ) l]
  · apply le_trans (min_le_right ..)
    field_simp
    linarith

def L_n_cost (n : ℕ) := n^32 * 9^(Nat.sqrt n+1)

structure BoardScale (n p l : ℕ) : Prop where
  degrees : p+2=l ∧ 5 ≤ p ∧ p+5 ≤ n
  short : ∀ g ∈ ({1,2,3} : Finset ℕ), n.choose p < 100 * (n-g).choose (p-1)
  products : ∀ e ∈ ({3,5} : Finset ℕ), 2*n.choose p ≤ 100 * (n-e).choose p
  inject : n < (n-p-1)^2 ∧ n < (n-p)^2
  board : n < (Nat.sqrt n+1)^2 ∧ (Nat.sqrt n+1)^2 ≤ 4*n ∧ Nat.sqrt n+1 ≤ n-p
  hit : ∀ i < Nat.sqrt n+1, n-i ≤ 3*(n-p-i) ∧ 0 < n-i
  mass : n.choose l ≤ 2*n.choose p ∧ n.choose p ≤ n.choose l
  cost : 100*n^5*(4*n^7*(n^4+1)+3) ≤ n^32

theorem boardCost {n p l : ℕ} (s : BoardScale n p l) :
    (100:ℝ)*n^5*(4*n^7*(n^4+1)+3) ≤ (n:ℝ)^32 ∧
    (L_n_cost n:ℝ) = (n:ℝ)^32 * 9^(Nat.sqrt n+1) :=
  ⟨by exact_mod_cast s.cost, by simp [L_n_cost]⟩

end PermExit1P3
