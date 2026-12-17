module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PermR107Core
open Module LinearMap

section
variable {K U V W T : Type*} [Field K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]

omit [FiniteDimensional K W] in
theorem composition_rank_lower (f : U →ₗ[K] V) (g : V →ₗ[K] W) :
    finrank K (range f) + finrank K (range g) ≤
      finrank K (range (g.comp f)) + finrank K V := by
  let h := g.comp f.range.subtype
  let l : ker h →ₗ[K] ker g :=
    (f.range.subtype.comp (ker h).subtype).codRestrict _ (fun x => x.property)
  have hi : Function.Injective l := by
    intro x y e
    have E := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext E)
  have hr : range h = range (g.comp f) := by
    unfold h
    rw [range_comp, range_comp, Submodule.range_subtype]
  have E := h.finrank_range_add_finrank_ker
  rw [hr] at E
  have := finrank_le_finrank_of_injective hi
  have := g.finrank_range_add_finrank_ker
  omega

omit [FiniteDimensional K T] in
/-- Restriction of an arbitrary bilinear pairing along two inclusions.
The rank loss is at most the sum of the two codimensions. -/
theorem pairing_pullback_codimension (p : V →ₗ[K] Dual K W)
    (l : U →ₗ[K] V) (r : T →ₗ[K] W) (hl : Function.Injective l)
    (hr : Function.Injective r) :
    finrank K U + finrank K T + finrank K (range p) ≤
      finrank K V + finrank K W + finrank K (range (r.dualMap.comp (p.comp l))) := by
  have h₁ := composition_rank_lower l p
  have h₂ := composition_rank_lower (p.comp l) r.dualMap
  rw [finrank_range_of_inj hl] at h₁
  rw [finrank_range_dualMap_eq_finrank_range, finrank_range_of_inj hr,
    Subspace.dual_finrank_eq] at h₂
  omega

omit [FiniteDimensional K T] in
/-- The actual projections always attain the minimum outer-envelope cost. -/
theorem endpoint_cost_minimal (p : V →ₗ[K] Dual K W)
    (l : U →ₗ[K] V) (r : T →ₗ[K] W) (hl : Function.Injective l)
    (hr : Function.Injective r) :
    finrank K U + finrank K T - finrank K (range (r.dualMap.comp (p.comp l))) ≤
      finrank K V + finrank K W - finrank K (range p) := by
  have := pairing_pullback_codimension p l r hl hr
  omega

omit [FiniteDimensional K T] in
theorem endprice (p : V →ₗ[K] Dual K W)
    (l : U →ₗ[K] V) (r : T →ₗ[K] W) (hl : Function.Injective l)
    (hr : Function.Injective r) {C : ℕ} (hC : 0 < C)
    (hV : finrank K V = C) (hW : finrank K W = C) (hp : finrank K (range p) = C) :
    (↑(finrank K U + finrank K T - finrank K (range (r.dualMap.comp (p.comp l)))) : ℝ) / C ≤
    min 1 ((↑(finrank K U) + ↑(finrank K T) : ℝ) / C) := by
  have h := endpoint_cost_minimal p l r hl hr
  rw [hV, hW, hp, Nat.add_sub_cancel] at h
  refine le_min ((div_le_one (by positivity : (0:ℝ) < C)).mpr (by exact_mod_cast h))
    (div_le_div_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.sub_le _ _

end

section
variable {K ι : Type*} [Field K] [Fintype ι]
  {V W : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, FiniteDimensional K (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
  [∀ i, FiniteDimensional K (W i)]

/-- Parent coefficients are included in the maps p i. This is a direct sum
on the *outer* spaces, never an independence assumption on the joint image. -/
def sumPairing (p : ∀ i, V i →ₗ[K] Dual K (W i)) :
    (∀ i, V i) →ₗ[K] Dual K (∀ i, W i) where
  toFun x :=
    { toFun := fun y => ∑ i, p i (x i) (y i)
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.mul_sum]

omit [∀ i, FiniteDimensional K (W i)] in
theorem sumPairing_rank (p : ∀ i, V i →ₗ[K] Dual K (W i)) :
    finrank K (range (sumPairing p)) = ∑ i, finrank K (range (p i)) := by
  classical
  let F : (∀ i, V i) →ₗ[K] (∀ i, range (p i)) := piMap (fun i => (p i).rangeRestrict)
  have hsur : Function.Surjective F := by
    intro y
    choose x hx using fun i => (y i).property
    exact ⟨x,funext (fun i => Subtype.ext (hx i))⟩
  have hk : ker (sumPairing p) = ker F := by
    ext x
    rw [mem_ker, mem_ker]
    constructor
    · intro hx
      funext i
      apply Subtype.ext
      ext z
      have hz := LinearMap.congr_fun hx (Pi.single i z)
      change ∑ j, p j (x j) (Pi.single i z j) = 0 at hz
      rw [Finset.sum_eq_single i] at hz
      · change p i (x i) z = 0
        simpa using hz
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    · intro hx
      apply LinearMap.ext
      intro y
      change ∑ i, p i (x i) (y i) = 0
      apply Finset.sum_eq_zero
      intro i _
      have hi : p i (x i) = 0 := congrArg Subtype.val (congrFun hx i)
      rw [hi]
      rfl
  have e₁ := (sumPairing p).finrank_range_add_finrank_ker
  rw [hk] at e₁
  have e₂ := LinearMap.finrank_range_add_finrank_ker (V := (∀ i, V i)) (V₂ := (∀ i, range (p i))) F
  let _ : ∀ i, Module.Free K (range (p i)) := fun i => Module.Free.of_divisionRing K (range (p i))
  have hdim := finrank_pi_fintype K (M := fun i => range (p i))
  rw [range_eq_top.mpr hsur, finrank_top, hdim] at e₂
  omega

/-- With the apolar pullback rank d, this supplies the unnormalized
endpoint input of the weighted budget. -/
theorem endpoint_from_pullback {U T : Type*}
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    (p : ∀ i, V i →ₗ[K] Dual K (W i))
    (l : U →ₗ[K] (∀ i, V i)) (r : T →ₗ[K] (∀ i, W i))
    (hl : Function.Injective l) (hr : Function.Injective r)
    {d : ℕ} (hd : finrank K (range (r.dualMap.comp ((sumPairing p).comp l))) = d) :
    finrank K U + finrank K T ≤ d +
      ∑ i, (finrank K (V i) + finrank K (W i) - finrank K (range (p i))) := by
  have h := pairing_pullback_codimension (sumPairing p) l r hl hr
  rw [sumPairing_rank, hd, finrank_pi_fintype, finrank_pi_fintype] at h
  have e : (∑ i, (finrank K (V i) + finrank K (W i) - finrank K (range (p i)))) +
      ∑ i, finrank K (range (p i)) = (∑ i, finrank K (V i)) + ∑ i, finrank K (W i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ =>
      Nat.sub_add_cancel (le_trans (p i).finrank_range_le (Nat.le_add_right _ _)))
  omega

end
end PermR107Core
