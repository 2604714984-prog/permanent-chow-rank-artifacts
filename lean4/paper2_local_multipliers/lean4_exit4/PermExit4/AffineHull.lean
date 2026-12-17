module
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
  {m : ℕ} {P : V} {φ : Y → V}

def liftPoint (K : Type*) [Field K] (φ : Y → V) (y : Y) : K × V := (1, φ y)

def hull (K : Type*) [Field K] [Module K V] (φ : Y → V) :=
  Submodule.span K (Set.range (liftPoint K φ))

def residual (φ : Y → V) (P : V) (y : Fin m → Y) := ∑ i, φ (y i) - P

theorem affine_iff [CharZero K] (hm : 0 < m) :
    (m : K)⁻¹ • P ∈ affineSpan K (Set.range φ) ↔ ((m : K), P) ∈ hull K φ := by
  have h : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [mem_affineSpan_iff_eq_affineCombination K V]
  constructor
  · rintro ⟨s, w, hw, hp⟩
    rw [affineCombination_eq_linear_combination _ _ _ hw] at hp
    have hs : ∑ i ∈ s, w i • liftPoint K φ i = ((1 : K), (m : K)⁻¹ • P) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, liftPoint, hw, hp]
    have he : ((m : K), P) = (m : K) • ∑ i ∈ s, w i • liftPoint K φ i := by
      rw [hs]
      ext <;> simp [smul_smul, h]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · intro hb
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hb
    rw [Finsupp.sum] at hc
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    simp [Prod.fst_sum, Prod.snd_sum, liftPoint] at h1 h2
    have hw : ∑ i ∈ c.support, (m : K)⁻¹ * c i = 1 := by
      rw [← mul_sum, h1, inv_mul_cancel₀ h]
    refine ⟨_, _, hw, ?_⟩
    rw [affineCombination_eq_linear_combination _ _ _ hw]
    simp_rw [mul_smul, ← Finset.smul_sum, h2]

theorem separator {S : Submodule K V} (h : P ∉ S) :
    ∃ L : V →ₗ[K] K, L P = 1 ∧ ∀ x ∈ S, L x = 0 := by
  obtain ⟨L, hL, hz⟩ := Submodule.exists_le_ker_of_notMem h
  exact ⟨(L P)⁻¹ • L, inv_mul_cancel₀ hL, fun x hx => by
    simp [show L x = 0 from hz hx]⟩

theorem constant_multiplier (h : ((m : K), P) ∉ hull K φ) :
    ∃ L : V →ₗ[K] K, ∀ y : Fin m → Y, L (residual φ P y) = 1 := by
  obtain ⟨L, hL, hz⟩ := separator h
  refine ⟨-(L.comp (LinearMap.inr K K V)), fun y => ?_⟩
  have e : ((0 : K), residual φ P y) = ∑ i, liftPoint K φ (y i) - ((m : K), P) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, liftPoint, residual]
  change -L (0, residual φ P y) = 1
  rw [e, map_sub, hL, hz _ (Submodule.sum_mem _ fun i _ =>
    Submodule.subset_span (Set.mem_range_self (y i)))]
  simp

/-- Equal ordered deletions. -/
def Away (i : Fin m) (x y : Fin m → Y) := ∀ j, j ≠ i → x j = y j

open scoped Classical in
def Balanced (K : Type*) [Field K] [Module K V] (φ : Y → V) (P : V)
    (s : Finset (Fin m → Y)) (μ : (Fin m → Y) → K) :=
  (∑ y ∈ s, μ y) = 1 ∧ ∀ i a,
    ∑ y ∈ s with Away i y a, μ y • residual φ P y = 0

theorem balanced_integral {s : Finset (Fin m → Y)} {μ : (Fin m → Y) → K}
    (h : Balanced K φ P s μ) (i : Fin m) (H : (Fin m → Y) → V →ₗ[K] K)
    (hh : ∀ x y, Away i x y → H x = H y) :
    ∑ y ∈ s, μ y * H y (residual φ P y) = 0 := by
  classical
  let d := fun y : Fin m → Y => fun j : {j // j ≠ i} => y j
  rw [← sum_fiberwise_of_maps_to (g := d) (t := s.image d) (fun y hy => mem_image_of_mem d hy)]
  refine sum_eq_zero fun b hb => ?_
  obtain ⟨a, _, rfl⟩ := mem_image.mp hb
  have e (y) : d y = d a ↔ Away i y a :=
    ⟨fun he j hj => congrFun he ⟨j, hj⟩, fun he => funext fun j => he j j.property⟩
  simp_rw [e]
  have ha := congrArg (H a) (h.2 i a)
  rw [map_sum, map_zero] at ha
  refine Eq.trans (sum_congr rfl fun y hy => ?_) ha
  rw [hh y a (mem_filter.mp hy).2, map_smul, smul_eq_mul]

theorem balanced_mem {s : Finset (Fin m → Y)} {μ : (Fin m → Y) → K}
    (hm : 0 < m) (h : Balanced K φ P s μ) : ((m : K), P) ∈ hull K φ := by
  by_contra hn
  obtain ⟨L, he⟩ := constant_multiplier hn
  have he' := balanced_integral h ⟨0, hm⟩ (fun _ => L) (fun _ _ _ => rfl)
  simp [he, h.1] at he'

theorem affine_failure [CharZero K] :
    (((2 : K), (0, 3)) : K × K × K) ∉ hull K (fun t : K => (t, (1 : K))) := by
  intro hb
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hb
  have h := congrArg Prod.fst hc
  have g := congrArg (fun v => v.2.2) hc
  simp [Prod.fst_sum, Prod.snd_sum, liftPoint, Finsupp.sum] at h g
  exact (by norm_num : (2 : K) ≠ 3) (h.symm.trans g)

end PermExit4

