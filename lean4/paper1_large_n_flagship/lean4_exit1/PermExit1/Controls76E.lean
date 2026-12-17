module

public import PermExit1.Roots

/-!
Four identical nonzero slots. All ranks are taken on the actual evaluation image,
its radicals and its two quotient presentations.
-/
@[expose] public section
noncomputable section
namespace PermExit1

open Finset Module MvPolynomial

universe u
variable {K : Type u} [Field K] [CharZero K]

/-- Each unordered pair appears twice in the square of the sum of the slots. -/
def sameSlotsGenerator (K : Type u) [Field K] : Layer K (Fin 4) 2 := fun _ => 2

theorem sameSlots_pair (K : Type u) [Field K] :
    top (n := 4) (j := 2) (by decide) (sameSlotsGenerator K) (sameSlotsGenerator K) = 24 := by
  norm_num [top_apply, sameSlotsGenerator, Sub, Nat.choose]

theorem sameSlots_ne (K : Type u) [Field K] [CharZero K] :
    sameSlotsGenerator K ≠ 0 := by
  intro h
  have hp := sameSlots_pair K
  rw [h, map_zero] at hp
  norm_num at hp

/-- The line is obtained from the square of a genuine cell operator with nonzero
coefficient in the common slot. -/
theorem sameSlots_image (v : Cell 4 → K) (hv : v ≠ 0) (L : Parent K 4)
    (hL : ∀ t, L t = v) :
    Phi L 2 (by decide) = K ∙ sameSlotsGenerator K := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨constantCoeff (act a.val ((linear K 4 v).val ^ 2)) / 2, ?_⟩
    funext S
    rw [phi_eval]
    simp only [hL, prod_const, S.property, Pi.smul_apply, sameSlotsGenerator, smul_eq_mul]
    rw [div_mul_cancel₀ _ (by norm_num)]
  · rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨g, hg⟩ := Function.ne_iff.mp hv
    change v g ≠ 0 at hg
    rw [← Submodule.smul_mem_iff _ (mul_ne_zero hg hg)]
    refine ⟨⟨X g * X g, (isHomogeneous_X K g).mul (isHomogeneous_X K g)⟩, ?_⟩
    funext S
    rw [phi_eval]
    simp only [hL, prod_const, S.property, sq, act_mul, act_X, pderiv_mul, pderiv_linear,
      map_add, pderiv_C, zero_mul, mul_zero, add_zero, zero_add, map_mul, constantCoeff_C,
      Pi.smul_apply, sameSlotsGenerator, smul_eq_mul, mul_two]

theorem sameSlots_ranks (V : Submodule K (Layer K (Fin 4) 2))
    (hV : V = K ∙ sameSlotsGenerator K) :
    let b : Layer K (Fin 4) 2 →ₗ[K] Dual K V :=
      (top (n := 4) (j := 2) (by decide)).compl₂ V.subtype
    finrank K V = 1 ∧ finrank K (V ⊓ LinearMap.ker b : Submodule K _) = 0 ∧
      finrank K (LinearMap.ker b) = 5 := by
  intro b
  let g := sameSlotsGenerator K
  have hg : g ∈ V := by rw [hV]; exact Submodule.mem_span_singleton_self g
  have hb : b g ⟨g, hg⟩ = 24 := sameSlots_pair K
  have h1 : finrank K V = 1 := hV ▸ finrank_span_singleton (K := K) (sameSlots_ne K)
  refine ⟨h1, ?_, ?_⟩
  · rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro x hxk
    obtain ⟨hx, hk⟩ := Submodule.mem_inf.mp hxk
    rw [hV, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    have hz : b (c • g) ⟨g, hg⟩ = 0 := by
      rw [LinearMap.mem_ker] at hk
      exact DFunLike.congr_fun hk ⟨g, hg⟩
    rw [map_smul, LinearMap.smul_apply, hb, smul_eq_mul] at hz
    rw [(mul_eq_zero.mp hz).resolve_right (by norm_num), zero_smul]
  · have hle := (LinearMap.range b).finrank_le
    rw [Subspace.dual_finrank_eq, h1] at hle
    have hne : finrank K (LinearMap.range b) ≠ 0 := by
      rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      intro h
      rw [h, LinearMap.zero_apply, LinearMap.zero_apply] at hb
      norm_num at hb
    have hd := b.finrank_range_add_finrank_ker
    rw [layer_finrank, show Nat.choose 4 2 = 6 by decide] at hd
    omega

/-- Regression 76E-N1. The two one-dimensional quotients do not identify the radicals. -/
theorem N1_sameSlots (v : Cell 4 → K) (hv : v ≠ 0) (L : Parent K 4)
    (hL : ∀ t, L t = v) :
    (finrank K (Phi L 2 (by decide)), finrank K (inner L 2 (by decide)),
      finrank K (outer L 2 (by decide)), finrank K (Qi L 2 (by decide)),
      finrank K (Qo L 2 (by decide))) = (1, 0, 5, 1, 1) := by
  have h : finrank K (Phi L 2 (by decide)) = 1 ∧
      finrank K (inner L 2 (by decide)) = 0 ∧ finrank K (outer L 2 (by decide)) = 5 :=
    sameSlots_ranks (Phi L 2 (by decide)) (sameSlots_image v hv L hL)
  obtain ⟨hp, hi, ho⟩ := h
  have hq := Htrue_add_inner L 2 (by decide)
  rw [hi, add_zero, hp, Htrue] at hq
  rw [hp, hi, ho, ← (roots_quot L 2 (by decide)).finrank_eq, hq]

theorem N1_no_radical_equiv (v : Cell 4 → K) (hv : v ≠ 0) (L : Parent K 4)
    (hL : ∀ t, L t = v) :
    ¬ Nonempty (↥(inner L 2 (by decide)) ≃ₗ[K] ↥(outer L 2 (by decide))) := by
  rintro ⟨e⟩
  have h := N1_sameSlots v hv L hL
  simp only [Prod.mk.injEq] at h
  have he := e.finrank_eq
  rw [h.2.1, h.2.2.1] at he
  exact (by decide : (0 : ℕ) ≠ 5) he

end PermExit1
