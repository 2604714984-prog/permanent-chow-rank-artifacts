import PCore
import PermExit1.F3Pencil
import Mathlib.Algebra.Algebra.Operations

/-!
A version of the cross argument in PermExit1.F3Cross which works before
any square-free reduction. Dimensions are measured in the linear space V.
Products are computed after a linear map into a commutative K-algebra.
-/

set_option maxHeartbeats 1200000
noncomputable section
namespace Paper1.Cross
open PermExit1 Module LinearMap
universe u v w z
variable {K : Type u} [Field K]
    {E : Type v} [AddCommGroup E] [Module K E]
    {V : Type w} [AddCommGroup V] [Module K V]
    {A : Type z} [CommRing A] [Algebra K A]

/-- A linear space of rows subject to the rectangle exchange relation. -/
def rows (f : V →ₗ[K] A) (u : E →ₗ[K] V) (J : Submodule K A) :
    Submodule K (E →ₗ[K] V) where
  carrier := {B | ∀ x z, f (u x) * f (B z) - f (u z) * f (B x) ∈ J}
  zero_mem' := by simp
  add_mem' := by
    intro B C hB hC x z
    simp only [LinearMap.add_apply, map_add, mul_add, add_sub_add_comm]
    exact J.add_mem (hB x z) (hC x z)
  smul_mem' := by
    intro c B hB x z
    simp only [LinearMap.smul_apply, map_smul, mul_smul_comm, ← smul_sub]
    exact J.smul_mem c (hB x z)

variable {u a : E →ₗ[K] V} {P : Submodule K V} {f : V →ₗ[K] A} {J : Submodule K A}

/-- Exchange twice using the same maximal-rank row a modulo P. -/
private theorem exchange (ha : a ∈ rows f u J)
    (best : ∀ B ∈ rows f u J, ∀ x, a x ∈ P → ∃ t, B x - a t ∈ P)
    (X W : Submodule K A)
    (gen : ∀ Y : Submodule K A,
      (∀ B ∈ rows f u J, ∀ z, f (u z) ∈ W → f (B z) ∈ Y) → X ≤ Y) :
    let U := (range u).map f
    let D := ((P.comap a).map u).map f
    (D * D) * X ≤ U * (J ⊔ W * P.map f) := by
  dsimp only
  let S := (range u).map f * (J ⊔ W * P.map f)
  rw [mul_assoc]
  apply Submodule.mul_le.mpr
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  change _ ≤ S.comap (LinearMap.mul K A (f (u y)))
  apply Submodule.mul_le.mpr
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  change X ≤ (S.comap (LinearMap.mul K A (f (u y)))).comap (LinearMap.mul K A (f (u x)))
  apply gen
  intro B hB z hz
  change f (u y) * (f (u x) * f (B z)) ∈ S
  obtain ⟨t, ht⟩ := best B hB x hx
  have add {b c : A} (h : b - c ∈ S) (g : c ∈ S) : b ∈ S :=
    (sub_add_cancel b c) ▸ S.add_mem h g
  have uj {r : E} {q : A} (hq : q ∈ J) : f (u r) * q ∈ S :=
    Submodule.mul_mem_mul ⟨_, mem_range_self u r, rfl⟩ (Submodule.mem_sup_left hq)
  have up {r : E} {q : V} (hq : q ∈ P) : f (u r) * (f (u z) * f q) ∈ S :=
    Submodule.mul_mem_mul ⟨_, mem_range_self u r, rfl⟩
      (Submodule.mem_sup_right (Submodule.mul_mem_mul hz ⟨_, hq, rfl⟩))
  apply add (c := f (u y) * (f (u z) * f (B x)))
  · rw [← mul_sub]
    exact uj (hB x z)
  apply add (c := f (u y) * (f (u z) * f (a t)))
  · rw [← mul_sub, ← mul_sub, ← map_sub]
    exact up ht
  rw [mul_left_comm]
  apply add (c := f (u z) * (f (u t) * f (a y)))
  · rw [← mul_sub]
    exact uj (ha y t)
  rw [mul_left_comm]
  exact up hy

private theorem fifth {U D C X : Submodule K A} (du : D ≤ U) (uu : U * U ≤ J)
    (dc : (D * D) * C ≤ U * J)
    (dx : (D * D) * X ≤ U * (J ⊔ U * (U ⊔ C))) :
    D ^ 5 * X ≤ J ^ 3 := by
  have dd : D * D ≤ J := (mul_le_mul' du du).trans uu
  have dp : (D * D) * (U ⊔ C) ≤ U * J := by
    rw [Submodule.mul_sup, mul_comm _ U]
    exact sup_le (mul_le_mul' le_rfl dd) dc
  have dj : (D * D) * (J ⊔ U * (U ⊔ C)) ≤ J * J := by
    rw [Submodule.mul_sup, mul_left_comm _ U]
    refine sup_le (mul_le_mul' dd le_rfl) ((mul_le_mul' le_rfl dp).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul' uu le_rfl
  have dx4 : (D * D) * ((D * D) * X) ≤ U * (J * J) := by
    refine (mul_le_mul' le_rfl dx).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl dj
  rw [show 5 = (2+2)+1 from rfl, pow_succ', pow_add, pow_two, mul_assoc, mul_assoc,
      pow_succ' J 2, pow_two]
  refine (mul_le_mul' du dx4).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul' uu le_rfl

private theorem cost [FiniteDimensional K E] [FiniteDimensional K V] (a u : E →ₗ[K] V)
    (P : Submodule K V) :
    finrank K (range u) + finrank K P ≤
      finrank K ((P.comap a).map u) + finrank K V := by
  let D := P.comap a
  have h := PermExit1.restrict_rank_add u D
  have hk := u.finrank_range_add_finrank_ker
  have hl := Submodule.finrank_mono (show D ⊓ ker u ≤ ker u from inf_le_right)
  have ha := (P.mkQ.comp a).finrank_range_add_finrank_ker
  have hq := P.finrank_quotient_add_finrank
  have hr := finrank_range_le (P.mkQ.comp a)
  have hc := (LinearMap.range (P.mkQ.comp a)).finrank_le
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at ha
  rw [PermExit1.rk, range_domRestrict] at h
  change _ + finrank K D = _ at ha
  change _ ≤ finrank K (D.map u) + _
  omega

/-- Choose a large subspace of a row, retaining ordinary products. -/
theorem on_cross [FiniteDimensional K E] [FiniteDimensional K V] [Infinite K]
    (f : V →ₗ[K] A) (J : Submodule K A) (u : E →ₗ[K] V)
    (C : Submodule K V) (e : E) (corner : u e ∈ C)
    (uu : (range u).map f * (range u).map f ≤ J)
    (cc : C.map f * C.map f ≤ J)
    (col : ∀ Y : Submodule K A, (∀ B ∈ rows f u J, f (B e) ∈ Y) → C.map f ≤ Y)
    (all : ∀ Y : Submodule K A, (∀ B ∈ rows f u J, ∀ z, f (B z) ∈ Y) → range f ≤ Y) :
    ∃ D ≤ range u, finrank K (range u) + finrank K ↥(range u ⊔ C) ≤
      finrank K D + finrank K V ∧ (D.map f) ^ 5 * range f ≤ J ^ 3 := by
  let P := range u ⊔ C
  obtain ⟨a, ha, best⟩ := F3.bestRow (rows f u J) P
  have du : (P.comap a).map u ≤ range u := LinearMap.map_le_range
  refine ⟨_, du, cost a u P, fifth (C := C.map f) (Submodule.map_mono du) uu ?_ ?_⟩
  · let W := (range u).map f ⊓ C.map f
    have h := exchange ha best (C.map f) W (fun Y hY => col Y (fun B hB =>
      hY B hB e ⟨⟨_, mem_range_self u e, rfl⟩, ⟨_, corner, rfl⟩⟩))
    have wp : W * P.map f ≤ J := by
      unfold P
      rw [Submodule.map_sup, Submodule.mul_sup]
      exact sup_le ((mul_le_mul' inf_le_left le_rfl).trans uu)
        ((mul_le_mul' inf_le_right le_rfl).trans cc)
    exact h.trans (mul_le_mul' le_rfl (sup_le le_rfl wp))
  · have h := exchange ha best (range f) ((range u).map f) (fun Y hY =>
      all Y (fun B hB z => hY B hB z ⟨_, mem_range_self u z, rfl⟩))
    simpa only [P, Submodule.map_sup] using h

end Paper1.Cross
