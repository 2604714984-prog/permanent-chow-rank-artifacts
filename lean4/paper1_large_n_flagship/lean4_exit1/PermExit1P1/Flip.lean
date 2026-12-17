module

public import PermExit1P1.MixedProjector

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N j : ℕ} {P B : LayerOp N j} {p : ℝ}

def siteFlip (i : Fin N) (e : Signs N) : Signs N := fun k =>
  if k = i then (!(e k).1,!(e k).2.1,(e k).2.2) else e k

def flipEquiv (i : Fin N) : Equiv.Perm (Signs N) :=
  Function.Involutive.toPerm (siteFlip i) (by
    intro e
    ext k <;> by_cases h : k = i <;> simp [siteFlip,h])

def addSymbol (i : Fin N) (e : Signs N) := recover (true,false) (e i)

theorem flipAdd (i : Fin N) (e : Signs N) : addSymbol i (siteFlip i e) = -addSymbol i e := by
  have he (x) : signR (!x) = -signR x := by cases x <;> simp [signR]
  simp [siteFlip,addSymbol,recover,he]
  ring

theorem addMagnitude (i : Fin N) (e : Signs N) : ‖addSymbol i e‖ ≤ 4 := by
  have he (x) : |signR x| = 1 := by cases x <;> simp [signR]
  rw [addSymbol,recover,norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (norm_nonneg _)).trans ?_
  norm_num [norm_mul,he]

theorem sameBitEntry (i : Fin N) (e : Signs N) (X Y : Slice N j)
    (h : bit X.val i = bit Y.val i) :
    restrictFrame j p (siteFlip i e) Y X = restrictFrame j p e Y X := by
  simp only [restrictFrame,submatrix_apply,effect,Matrix.smul_apply,frame,of_apply]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · subst k
    rw [h]
    simp [site,localDiag,siteFlip]
  simp [siteFlip,hk]

def weightAt (P : LayerOp N j) (p : ℝ) (e : Signs N) :=
  (normalized (P*restrictFrame j p e)).re

theorem weightFlip {i : Fin N} (e : Signs N) (h : mark j i * P = P * mark j i) :
    weightAt P p (siteFlip i e) = weightAt P p e := by
  suffices he : (P*restrictFrame j p (siteFlip i e)).trace =
      (P*restrictFrame j p e).trace by rw [weightAt,weightAt,normalized,normalized,he]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  by_cases ht : bit X.val i = bit Y.val i
  · rw [sameBitEntry i e X Y ht]
  have hh := congrArg (fun A : LayerOp N j => A X Y) h
  simp only [mark,diagonal_mul,mul_diagonal] at hh
  by_cases hx : i ∈ X.val <;> by_cases hy : i ∈ Y.val <;> simp_all [bit]

def rowTrace (P : LayerOp N j) (p : ℝ) (i : Fin N) (G : Signs N → ℂ) :=
  ∑ e, (weightAt P p e:ℂ) * addSymbol i e * G e

theorem pureVanish {i : Fin N} (h : mark j i * P = P * mark j i)
    {G : Signs N → ℂ} (hg : ∀ e, G (siteFlip i e) = G e) : rowTrace P p i G = 0 := by
  have he : rowTrace P p i G = -rowTrace P p i G := by
    unfold rowTrace
    conv_lhs => rw [← Equiv.sum_comp (flipEquiv i)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun e _ => ?_
    change (weightAt P p (siteFlip i e):ℂ) * addSymbol i (siteFlip i e) * G (siteFlip i e) = _
    rw [weightFlip e h,flipAdd,hg,mul_neg,neg_mul]
  have hh : (2:ℂ) * rowTrace P p i G = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact he
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

end Perm86.P1
