module
public import PermAllN.Full
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Order.Filter.Finite

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

open Filter
variable {K I : Type*} [Field K] {n : ℕ}

/-- A coordinate along a one-parameter family. -/
def Reg (f : K → K) := ∃ p : Polynomial K, ∀ t, f t = p.eval t

namespace Reg
variable {f g : K → K}

theorem const (c : K) : Reg (fun _ : K => c) := ⟨Polynomial.C c, by simp⟩
theorem param : Reg (fun t : K => t) := ⟨Polynomial.X, by simp⟩
theorem add (hf : Reg f) (hg : Reg g) : Reg (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, by simp [hp,hq]⟩
theorem sub (hf : Reg f) (hg : Reg g) : Reg (fun t => f t - g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q, by simp [hp,hq]⟩
theorem mul (hf : Reg f) (hg : Reg g) : Reg (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, by simp [hp,hq]⟩
theorem pow (hf : Reg f) (i : ℕ) : Reg (fun t => f t ^ i) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^i, by simp [hp]⟩
theorem sum (s : Finset I) (F : K → I → K) (h : ∀ i, Reg (fun t => F t i)) :
    Reg (fun t => ∑ i ∈ s, F t i) := by
  choose p hp using h
  exact ⟨∑ i ∈ s, p i, by simp [hp, Polynomial.eval_finsetSum]⟩
theorem prod (s : Finset I) (F : K → I → K) (h : ∀ i, Reg (fun t => F t i)) :
    Reg (fun t => ∏ i ∈ s, F t i) := by
  choose p hp using h
  exact ⟨∏ i ∈ s, p i, by simp [hp, Polynomial.eval_prod]⟩

theorem eventually {c : K} (hf : Reg f) (hne : f c ≠ 0) : ∀ᶠ t in cofinite, f t ≠ 0 := by
  obtain ⟨p,hp⟩ := hf
  have h : p ≠ 0 := by intro h; simp [hp,h] at hne
  simp_rw [hp]
  exact Polynomial.eventually_cofinite_not_isRoot h

theorem lin [Fintype I] (l : (I → K) →ₗ[K] K) (v : K → I → K)
    (h : ∀ i, Reg (fun t => v t i)) : Reg (fun t => l (v t)) := by
  classical
  have he (t) : v t = ∑ i, v t i • Pi.single i (1:K) := by
    funext j
    simp [Pi.single_apply, mul_ite]
  conv => arg 1; ext t; rw [he, map_sum]; simp only [map_smul, smul_eq_mul]
  exact sum _ _ fun i => (h i).mul (const _)

theorem det [Fintype I] [DecidableEq I] (A : K → Matrix I I K)
    (h : ∀ i j, Reg (fun t => A t i j)) : Reg (fun t => (A t).det) := by
  simp_rw [Matrix.det_apply']
  apply sum
  intro σ
  exact (const _).mul (prod _ _ fun i => h _ _)

end Reg

theorem good_open (q : K → Sq K (Fin n)) (h : ∀ S, Reg fun t => q t S)
    (c : K) (hc : Good (q c)) : ∀ᶠ t in cofinite, Good (q t) := by
  classical
  suffices hh : ∀ᶠ t in cofinite, ∀ j : Fin (n+1), 2*j.val+2 ≤ n →
      Function.Injective (testMap (q t) j.val) from
    hh.mono fun t ht k hk => ht ⟨k,by omega⟩ hk
  apply eventually_all.mpr
  intro j
  by_cases hj : 2*j.val+2 ≤ n
  · let k := j.val
    obtain ⟨l,hl⟩ := (testMap (q c) k).exists_leftInverse_of_injective
      (ker_eq_bot.mpr (hc k hj))
    let A := fun t => LinearMap.toMatrix' (l.comp (testMap (q t) k))
    have hA : Reg (fun t => (A t).det) := by
      apply Reg.det
      intro i r
      let e : Layer K (Fin n) k := Pi.single r 1
      let L := (LinearMap.proj i).comp (l.comp (sqMul.flip (embedLayer e)))
      exact Reg.lin L q h
    have hne : (A c).det ≠ 0 := by simp [A,hl]
    apply (hA.eventually hne).mono
    intro t ht _ x y hxy
    apply Matrix.mulVec_injective_of_det_ne_zero ht
    simp only [A, toMatrix'_mulVec, comp_apply]
    exact congrArg l hxy
  · exact Eventually.of_forall fun _ he => (hj he).elim

end PermAllN
