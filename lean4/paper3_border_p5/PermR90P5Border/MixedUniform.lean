module

public import PermR90P5Border.AxisCubic
public import PermR90P5Border.MixedRank

/-! Recover the graph entries and their squares in the actual unsaturated order.
The linear and quadratic projection hypotheses concern dual functionals on that
order, so no residue is taken separately on the individual generic factors. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Axis
open Module Finset IsLocalRing Cubic Mixed

variable {F : Type*} [Field F] {T : Table F 5 15} {O : ValuationSubring F}
    {swap : Bool} {a : Fin 5} (G : ∀ i, PlaneGraph T O i (U swap a)) (I : Finset (Fin 15))

local notation "κ" => ResidueField O
local notation "A" => Order.Fiber (X G I)
local notation "𝔪" => Order.rad (X G I)
local notation "ξ" => (fun i => Order.red (X G I) (Order.gen (X G I) i))

/-- The witness need only have one component equal to a nonzero scalar
matrix. It proves the lower bound on the number of edges in the constant
space at the same time that it excludes all squares when s = 11. -/
theorem mixed_uniform
    (C : Submodule κ (Q κ)) {s l : ℕ}
    (hs : 10 ≤ s) (hl : l ≤ 11) (hc : 7 ≤ finrank κ C)
    (hfull : s = 10 → 10 ≤ finrank κ C)
    (h1 : ∀ f : Dual κ A, ∃ g : Dual κ A, (∀ u ∈ 𝔪^2, g u = 0) ∧ ∀ i, g (ξ i) = f (ξ i))
    (h2 : ∀ f : Dual κ A, ∃ g : Dual κ A, (∀ u ∈ 𝔪^3, g u = 0) ∧
      ∀ i j, g (ξ i * ξ j) = f (ξ i * ξ j))
    (hw : ∃ r, r ≠ a ∧ ∃ (f : Dual κ A) (c : κ), c ≠ 0 ∧ (∀ u ∈ 𝔪^2, f u = 0) ∧
      ∀ b j, f (bar G I j (cell swap r b)) = if b = j then c else 0)
    (hδ : ∀ r, r ≠ a → ∀ f : Dual κ A, (∀ u ∈ 𝔪^2, f u = 0) →
      leak (C.map (delta (fun b j => f (bar G I j (cell swap r b))))) (edges κ) ≤ l - s)
    (hsq : (∀ r, r ≠ a → ∀ j b, bar G I j (cell swap r b) =
      if b = j then bar G I 0 (cell swap r 0) else 0) →
      ∀ r, r ≠ a → ∀ f : Dual κ A, (∀ u ∈ 𝔪^3, f u = 0) →
        f (bar G I 0 (cell swap r 0) ^ 2) ≠ 0 → finrank κ C ≤ l - s) :
    Regular G I ∧ 7 ≤ hit C (edges κ) := by
  let Y := fun j r b => bar G I j (cell swap r b)
  have hδ' (r) (hr : r ≠ a) (f : Dual κ A) :
      leak (C.map (delta (fun b j => f (Y j r b)))) (edges κ) ≤ l - s := by
    obtain ⟨g,hg,hfg⟩ := h1 f
    have he : (fun b j => f (Y j r b)) = (fun b j => g (bar G I j (cell swap r b))) := by
      funext b j
      unfold Y
      rw [bar_other G I _ _ _ hr]
      exact (hfg _).symm
    rw [he]
    exact hδ r hr g hg
  obtain ⟨r,hr,f,c,hc',hf,he⟩ := hw
  obtain ⟨hedge,_,hform⟩ := regular_uniform Y a C hs hl hc hfull hδ' ⟨r,hr,f,c,hc',he⟩
  constructor
  · refine ⟨fun r => bar G I 0 (cell swap r 0), ?_, ?_⟩
    · intro j t b
      by_cases ht : t = a
      · subst t
        dsimp only
        rw [bar_axis, bar_axis, ite_eq_left rfl]
      exact hform t ht j b
    · intro t ht
      rw [← Module.forall_dual_apply_eq_zero_iff κ]
      intro φ
      obtain ⟨g,hg,hφ⟩ := h2 φ
      have hz : g (bar G I 0 (cell swap t 0) ^ 2) = 0 := by
        by_contra hn
        have := hsq hform t ht g hg hn
        omega
      dsimp only
      rw [bar_other G I 0 _ 0 ht, pow_two] at hz ⊢
      exact (hφ _ _).symm.trans hz
  · by_cases heq : s = 10
    · exact (by decide : 7 ≤ 9).trans (hedge heq)
    have ht := hδ r hr f hf
    rw [uniform_image _ c hc' he C] at ht
    have := leak_hit C (edges κ)
    omega

end PermR90P5Border.Bridge.Axis

