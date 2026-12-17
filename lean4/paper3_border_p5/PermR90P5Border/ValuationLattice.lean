module

public import PermR90P5Border.ComplementaryArcAnd14
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! Saturated subspace specialization and complementary contraction over any valuation subring.
No discreteness, finite generation of the maximal ideal, or choice of a uniformizer is used. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Module LinearMap Finset

variable {F k : Type*} [Field F] [Field k] (O : ValuationSubring F)
    (π : O →+* k) (onto : Function.Surjective π) {α β : Type*}

/-- Image in the residue vector space of the intersection with the integral lattice. -/
def special (E : Submodule F (α → F)) : Submodule k (α → k) where
  carrier := {x | ∃ v : α → O, (fun i => (v i : F)) ∈ E ∧ (fun i => π (v i)) = x}
  zero_mem' := by
    refine ⟨fun _ => 0, ?_, ?_⟩
    · exact E.zero_mem
    · funext i; exact map_zero _
  add_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    refine ⟨v + w, E.add_mem hv hw, ?_⟩
    funext i; exact map_add π _ _
  smul_mem' := by
    rintro c _ ⟨v, hv, rfl⟩
    obtain ⟨a, rfl⟩ := onto c
    refine ⟨a • v, E.smul_mem (a : F) hv, ?_⟩
    funext i; exact map_mul π _ _

theorem mem_special {E : Submodule F (α → F)} {x : α → k} :
    x ∈ special O π onto E ↔
      ∃ v : α → O, (fun i => (v i : F)) ∈ E ∧ (fun i => π (v i)) = x := Iff.rfl

theorem special_mono {E E' : Submodule F (α → F)} (h : E ≤ E') :
    special O π onto E ≤ special O π onto E' := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, h hv, rfl⟩

@[simp] theorem special_bot :
    special O π onto (⊥ : Submodule F (α → F)) = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨v, hv, rfl⟩
  rw [Submodule.mem_bot] at hv ⊢
  funext i
  have hi : v i = 0 := Subtype.ext (congrFun hv i)
  rw [hi, map_zero]; rfl

variable [Fintype α]

/-- Scale by a coordinate with maximal multiplicative valuation. -/
theorem integral_pivot {E : Submodule F (α → F)} (h : E ≠ ⊥) :
    ∃ (i : α) (w : α → O), (fun a => (w a : F)) ∈ E ∧ w i = 1 := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun a => O.valuation (v a)) ⟨j, mem_univ _⟩
  have hi0 : v i ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := (O.valuation_le_iff _ _).mp (hi j (mem_univ _))
    rw [hz, mul_zero] at ha
    exact hj ha.symm
  choose w hw using fun a => (O.valuation_le_iff _ _).mp (hi a (mem_univ _))
  refine ⟨i, w, ?_, ?_⟩
  · have he : (fun a => (w a : F)) = (v i)⁻¹ • v := by
      funext a
      rw [Pi.smul_apply, smul_eq_mul, ← hw a, mul_comm (w a : F), inv_mul_cancel_left₀ hi0]
    rw [he]
    exact E.smul_mem _ hv
  · apply Subtype.ext
    apply mul_right_cancel₀ hi0
    exact (hw i).trans (one_mul _).symm

/-- Removing the pivot line lowers the dimension by exactly one. -/
theorem drop_dimension (E : Submodule F (α → F)) (i : α) {v : α → F}
    (hv : v ∈ E) (hi : v i = 1) :
    finrank F ↥(E ⊓ ker (LinearMap.proj i)) + 1 = finrank F E := by
  let f : (α → F) →ₗ[F] F := LinearMap.proj i
  have hs : Function.Surjective (f.domRestrict E) := by
    intro c
    refine ⟨⟨c • v, E.smul_mem _ hv⟩, ?_⟩
    change c * v i = c
    rw [hi, mul_one]
  have hr := restricted_rank f E
  rw [range_eq_top.mpr hs, finrank_top, finrank_self, add_comm] at hr
  exact hr

omit [Fintype α] in
/-- Zeroing a pivot can be imposed before specialization by correcting a lift. -/
theorem special_drop (E : Submodule F (α → F)) (i : α) {w : α → O}
    (hw : (fun a => (w a : F)) ∈ E) (hi : w i = 1) :
    special O π onto (E ⊓ ker (LinearMap.proj i)) =
      special O π onto E ⊓ ker (LinearMap.proj i) := by
  apply le_antisymm
  · rintro _ ⟨v, ⟨hv, hv0⟩, rfl⟩
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    have hz : v i = 0 := Subtype.ext (mem_ker.mp hv0)
    change π (v i) = 0
    rw [hz, map_zero]
  · rintro _ ⟨⟨v, hv, rfl⟩, hv0⟩
    have hπ : π (v i) = 0 := mem_ker.mp hv0
    refine ⟨v - v i • w, ⟨E.sub_mem hv (E.smul_mem (v i : F) hw), ?_⟩, ?_⟩
    · apply mem_ker.mpr
      change ((v i - v i * w i : O) : F) = 0
      rw [hi, mul_one, sub_self]; rfl
    · funext a
      change π (v a - v i * w a) = π (v a)
      rw [map_sub, map_mul, hπ, zero_mul, sub_zero]

/-- Saturated reduction preserves dimension over arbitrary valuation rings. -/
theorem finrank_special (E : Submodule F (α → F)) :
    finrank k (special O π onto E) = finrank F E := by
  induction hn : finrank F E using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases he : E = ⊥
    · rw [← hn, he, special_bot, finrank_bot, finrank_bot]
    obtain ⟨i, w, hw, hi⟩ := integral_pivot O he
    have hF := drop_dimension E i hw (congrArg O.subtype hi)
    let N : Submodule F (α → F) := E ⊓ ker (LinearMap.proj i)
    have hN : finrank F N + 1 = n := hF.trans hn
    have hk := drop_dimension (special O π onto E) i
        (v := fun a => π (w a)) ⟨w, hw, rfl⟩ (by rw [hi, map_one])
    rw [← hk, ← special_drop O π onto E i hw hi, ih _ (show finrank F N < n by omega) N rfl]
    exact hN

/-- An integral matrix whose columns belong to the given space and which fixes it
pointwise. This supplies a direct summand even when the valuation is nondiscrete. -/
theorem integral_projection (E : Submodule F (α → F)) :
    ∃ P : α → α → O, (∀ i, (fun j => (P j i : F)) ∈ E) ∧
      ∀ x ∈ E, ∀ i, ∑ j, (P i j : F) * x j = x i := by
  classical
  induction hn : finrank F E using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases he : E = ⊥
    · subst E
      refine ⟨fun _ _ => 0, fun _ => Submodule.zero_mem _, ?_⟩
      rintro x hx
      rw [Submodule.mem_bot] at hx
      simp [hx]
    obtain ⟨a, w, hw, ha⟩ := integral_pivot O he
    let N : Submodule F (α → F) := E ⊓ ker (LinearMap.proj a)
    have hN : finrank F N + 1 = n :=
      (drop_dimension E a hw (congrArg O.subtype ha)).trans hn
    obtain ⟨P, hc, hf⟩ := ih _ (show finrank F N < n by omega) N rfl
    let u : α → O := fun i => w i - ∑ j, P i j * w j
    have hu : (fun i => (u i : F)) ∈ E := by
      have hsum : (fun i => (u i : F)) = (fun i => (w i : F)) -
          ∑ j, (w j : F) • (fun i => (P i j : F)) := by
        funext i
        change O.subtype (w i - ∑ j, P i j * w j) = _
        simp only [map_sub, map_sum, map_mul, ValuationSubring.subtype_apply, Pi.sub_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hsum]
      exact E.sub_mem hw (E.sum_mem (fun j _ => E.smul_mem _ (hc j).1))
    refine ⟨fun i j => P i j + if j = a then u i else 0, ?_, ?_⟩
    · intro j
      by_cases hj : j = a
      · simp only [hj, ↓reduceIte]
        exact E.add_mem (hc a).1 hu
      · simp only [hj, ↓reduceIte, add_zero]
        exact (hc j).1
    · intro x hx i
      have hz : x - x a • (fun j => (w j : F)) ∈ N := by
        refine ⟨E.sub_mem hx (E.smul_mem _ hw), mem_ker.mpr ?_⟩
        change x a - x a * (w a : F) = 0
        rw [ha]
        exact sub_eq_zero.mpr (mul_one _).symm
      have hb := hf _ hz i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib] at hb
      simp_rw [show ∀ j, (P i j : F) * (x a * (w j : F)) =
        (P i j : F) * (w j : F) * x a from fun _ => by ring, ← sum_mul] at hb
      change ∑ j, O.subtype (P i j + if j = a then u i else 0) * x j = x i
      simp only [map_add, apply_ite O.subtype, map_zero, add_mul, ite_mul, zero_mul,
        sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, u, map_sub, map_sum, map_mul,
        ValuationSubring.subtype_apply]
      linear_combination hb


/-- If the reductions of integral columns are independent, they already span the
whole saturated special fiber of their generic span. -/
theorem saturated_basis {ι : Type*} [Fintype ι] (b : ι → α → O)
    (li : LinearIndependent k (fun j i => π (b j i))) :
    special O π onto (Submodule.span F (Set.range (fun j i => (b j i : F)))) =
      Submodule.span k (Set.range (fun j i => π (b j i))) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨b j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  · rw [finrank_special, finrank_span_eq_card li]
    exact finrank_range_le_card _

variable [DecidableEq α] [Fintype β]

/-- Complementary contraction on two actual saturated limits. Only the total matrix
is integral; neither input vector family has an integrality assumption. -/
theorem valuation_complementary {τ σ : Type*} [Fintype τ] [DecidableEq τ] [Fintype σ]
    (I J : Finset τ) (split : IsCompl I J)
    (x : τ → σ → α → F) (y : τ → σ → β → F)
    (Q : α → β → O)
    (E : Submodule F (α → F)) (W : Submodule k (α → k))
    (G : Submodule F (β → F)) (Z : Submodule k (β → k))
    (fixed : ∀ t ∈ J, ∀ s, x t s ∈ E)
    (out : ∀ t ∈ I, ∀ s, y t s ∈ G)
    (total : ∀ i b, (Q i b : F) = ∑ t, ∑ s, x t s i * y t s b)
    (Θ : Dual k (α → k) →ₗ[k] (β → k))
    (value : ∀ f b, Θ f b = ∑ i, coordinates f i * π (Q i b))
    (hk : ker Θ = W.dualAnnihilator) (hr : range Θ ≤ Z) :
    finrank k W ≤ hit (special O π onto G) Z + hit (special O π onto E) W := by
  obtain ⟨P, hP, hfix⟩ := integral_projection O E
  exact integral_complementary π onto O.subtype I J split x y P Q
    (special O π onto E) W (special O π onto G) Z G
    (fun i => ⟨fun j => P j i, hP i, rfl⟩)
    (fun t ht s => hfix _ (fixed t ht s)) out total (fun z hz => ⟨z, hz, rfl⟩)
    Θ value hk hr

end PermR90P5Border.Bridge

