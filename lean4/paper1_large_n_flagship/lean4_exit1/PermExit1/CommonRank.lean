module

public import PermExit1.SharedCore
public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! Common input, two actual kernels and their dual contact space. -/
@[expose] public section
noncomputable section
namespace PermExit1
open Module LinearMap

variable {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

abbrev rk (B : U →ₗ[K] V) := finrank K (range B)
abbrev stack (B : U →ₗ[K] V) (C : U →ₗ[K] W) := B.prod C

def contact (B : U →ₗ[K] V) (C : U →ₗ[K] W) :=
  finrank K ↥(range B.dualMap ⊓ range C.dualMap)

variable [FiniteDimensional K U] (B : U →ₗ[K] V) (C : U →ₗ[K] W)

theorem restrict_rank_add (S : Submodule K U) :
    rk (B.domRestrict S) + finrank K ↥(S ⊓ ker B) = finrank K S := by
  have h := (B.domRestrict S).finrank_range_add_finrank_ker
  rw [ker_domRestrict, ← S.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

theorem joinRank :
    rk (stack B C) = rk B + rk (C.domRestrict (ker B)) ∧
    rk (stack B C) = rk C + rk (B.domRestrict (ker C)) := by
  have h := (B.prod C).finrank_range_add_finrank_ker
  rw [ker_prod] at h
  have h' := restrict_rank_add B (ker C)
  rw [inf_comm] at h'
  have h'' := restrict_rank_add C (ker B)
  have hb := B.finrank_range_add_finrank_ker
  have hc := C.finrank_range_add_finrank_ker
  unfold stack rk at *
  omega

theorem finrank_range_sub_ker_restrict :
    rk (stack B C) - rk B = rk (C.domRestrict (ker B)) := by
  rw [(joinRank B C).1, Nat.add_sub_cancel_left]

theorem trueContact : contact B C + rk (stack B C) = rk B + rk C := by
  unfold contact rk stack
  rw [range_dualMap_eq_dualAnnihilator_ker, range_dualMap_eq_dualAnnihilator_ker,
    ← Submodule.dualAnnihilator_sup_eq]
  have h := (B.prod C).finrank_range_add_finrank_ker
  rw [ker_prod] at h
  have hb := B.finrank_range_add_finrank_ker
  have hc := C.finrank_range_add_finrank_ker
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (ker B) (ker C)
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (ker B ⊔ ker C)
  omega

theorem contact_eq :
    rk (B.domRestrict (ker C)) + contact B C = rk B ∧
    rk (C.domRestrict (ker B)) + contact B C = rk C := by
  have h := trueContact B C
  obtain ⟨h₁, h₂⟩ := joinRank B C
  omega

theorem contact_target (h : Function.Surjective C) [FiniteDimensional K W] :
    rk (C.domRestrict (ker B)) + contact B C = finrank K W := by
  rw [(contact_eq B C).2, rk, range_eq_top.mpr h, finrank_top]

theorem contact_zero : contact B (0 : U →ₗ[K] W) = 0 := by
  have h := (contact_eq B (0 : U →ₗ[K] W)).2
  rw [show rk (0 : U →ₗ[K] W) = 0 by unfold rk; rw [LinearMap.range_zero, finrank_bot]] at h
  omega

/-- Restrict a perfect pairing to two arbitrary subspaces, retaining outside dimensions. -/
theorem perfectRestrict [FiniteDimensional K V] (e : U ≃ₗ[K] Dual K V)
    (A : Submodule K U) (D : Submodule K V) :
    finrank K A + finrank K D ≤ finrank K V +
      rk ((e.toLinearMap.domRestrict A).compl₂ D.subtype) := by
  let f := (e.toLinearMap.domRestrict A).compl₂ D.subtype
  have h : (ker f).map (e.toLinearMap.domRestrict A) ≤ D.dualAnnihilator := by
    rintro _ ⟨x, hx, rfl⟩
    apply (D.mem_dualAnnihilator _).mpr
    intro y hy
    exact LinearMap.congr_fun (mem_ker.mp hx) ⟨y, hy⟩
  have hi : Function.Injective (e.toLinearMap.domRestrict A) :=
    e.injective.comp A.injective_subtype
  have h' := Submodule.finrank_mono h
  rw [← ((ker f).equivMapOfInjective _ hi).finrank_eq] at h'
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq D
  have hf := f.finrank_range_add_finrank_ker
  change _ ≤ _ + finrank K (range f)
  omega

/-- Descend through both specified radicals and check the values on representatives. -/
theorem descendPair (b : U →ₗ[K] V →ₗ[K] K)
    (A : Submodule K U) (D : Submodule K V)
    (hA : A = ker b) (hD : D = ker b.flip) :
    ∃ e : (U ⧸ A) ≃ₗ[K] Dual K (V ⧸ D), ∀ x y, e (A.mkQ x) (D.mkQ y) = b x y := by
  let q := b.liftQ₂ A D hA.le hD.le
  have l : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).mpr
    intro x
    obtain ⟨x, rfl⟩ := A.mkQ_surjective x
    intro hx
    apply (Submodule.Quotient.mk_eq_zero A).mpr
    rw [hA, mem_ker]
    exact LinearMap.ext fun y => LinearMap.congr_fun hx (D.mkQ y)
  have r : Function.Injective q.flip := by
    apply (injective_iff_map_eq_zero q.flip).mpr
    intro y
    obtain ⟨y, rfl⟩ := D.mkQ_surjective y
    intro hy
    apply (Submodule.Quotient.mk_eq_zero D).mpr
    rw [hD, mem_ker]
    exact LinearMap.ext fun x => LinearMap.congr_fun hy (A.mkQ x)
  exact ⟨LinearEquiv.ofBijective q ⟨l, flip_injective_iff₁.mp r⟩, fun _ _ => rfl⟩

end PermExit1
