module

public import PermExit1.Square
public import Mathlib.Data.Sym.Card

/-! Degree-wise width via multiset-indexed monomials in a basis of the first image. -/

@[expose] public section
noncomputable section
namespace PermExit1

open Module MvPolynomial

universe u
variable {K : Type u} [Field K] {n j w r : ℕ}

/-- Choose degree-one lifts once. Repeated basis elements are allowed in the products. -/
def widthWord (a : Fin w → Op K n 1) (S : Sym (Fin w) j) : Poly K n :=
  ((S : Multiset (Fin w)).map fun i ↦ (a i).val).prod

theorem widthWord_mem (a : Fin w → Op K n 1) (S : Sym (Fin w) j) :
    widthWord a S ∈ opSpace K n j := by
  have h (s : Multiset (Fin w)) :
      IsHomogeneous (σ := Cell n) (R := K) ((s.map fun i ↦ (a i).val).prod) s.card := by
    induction s using Multiset.induction_on with
    | empty => simpa using isHomogeneous_one (Cell n) K
    | cons i s ih =>
      have ha : IsHomogeneous (a i).val 1 := (a i).property
      simpa [Nat.add_comm] using ha.mul ih
  change IsHomogeneous _ j
  simpa only [widthWord, show (S : Multiset (Fin w)).card = j from S.2] using h S

/-- A basis in degree one spans all higher images by multisets of basis letters.
No independence is assumed in higher degrees. -/
theorem width_span (F : Poly K n →ₗ[K] Sq K (Fin n))
    (hmul : ∀ a b, F (a*b) = sqMul (F a) (F b))
    (a : Fin w → Op K n 1)
    (ha : ∀ p : Op K n 1, ∃ c : Fin w → K, ∑ i, c i • F (a i).val = F p.val)
    (p : Poly K n) (hp : p ∈ opSpace K n j) :
    F p ∈ Submodule.span K (Set.range fun S : Sym (Fin w) j ↦ F (widthWord a S)) := by
  induction j generalizing p with
  | zero =>
    change p ∈ homogeneousSubmodule (Cell n) K 0 at hp
    rw [homogeneousSubmodule_zero, Submodule.one_eq_span, Submodule.mem_span_singleton] at hp
    obtain ⟨c, rfl⟩ := hp
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨Sym.nil, by simp [widthWord]⟩
  | succ j ih =>
    change p ∈ homogeneousSubmodule (Cell n) K (j+1) at hp
    rw [← homogeneousSubmodule_one_pow K (j+1), pow_succ', homogeneousSubmodule_one_pow] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro x hx y hy
      obtain ⟨c, hc⟩ := ha ⟨x, hx⟩
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (ih y hy)
      change ∑ i, c i • F (a i).val = F x at hc
      rw [hmul, ← hc, ← hd]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      apply Submodule.sum_mem
      intro S _
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨Sym.cons i S, ?_⟩
      simp [widthWord, Sym.coe_cons, hmul]
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy

/-- Symmetric power in basis coordinates. The coefficient space has one coordinate for
each multiset of length j of the basis of the actual first image. -/
theorem width_surj (F : Poly K n →ₗ[K] Sq K (Fin n))
    (hmul : ∀ a b, F (a*b) = sqMul (F a) (F b))
    (f : Op K n 1 →ₗ[K] Layer K (Fin n) 1) (g : Op K n j →ₗ[K] Layer K (Fin n) j)
    (hf : ∀ a, embedLayer (f a) = F a.val) (hg : ∀ a, embedLayer (g a) = F a.val) :
    ∃ T : (Sym (Fin (finrank K f.range)) j → K) →ₗ[K] g.range, Function.Surjective T := by
  let b := finBasis K f.range
  choose a ha using fun i ↦ (b i).property
  have hfirst (p : Op K n 1) : ∃ c : Fin (finrank K f.range) → K,
      ∑ i, c i • F (a i).val = F p.val := by
    refine ⟨fun i ↦ b.repr (f.rangeRestrict p) i, ?_⟩
    have e := congrArg (fun x : f.range ↦ embedLayer x.val) (b.sum_repr (f.rangeRestrict p))
    change embedLayer ((∑ i, b.repr (f.rangeRestrict p) i • b i : f.range).val) =
      embedLayer (f p) at e
    simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, ← ha, hf] using e
  let v : Sym (Fin (finrank K f.range)) j → Op K n j :=
    fun S ↦ ⟨widthWord a S, widthWord_mem a S⟩
  refine ⟨g.rangeRestrict ∘ₗ Fintype.linearCombination K v, ?_⟩
  rintro ⟨_, p, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (width_span F hmul a hfirst p.val p.property)
  refine ⟨c, Subtype.ext ?_⟩
  change g (Fintype.linearCombination K v c) = g p
  apply embedLayer_injective
  rw [hg, hg, Fintype.linearCombination_apply, Submodule.coe_sum, map_sum]
  simpa only [Submodule.coe_smul, map_smul, v] using hc

theorem widthPhi (F : Poly K n →ₗ[K] Sq K (Fin n))
    (hmul : ∀ a b, F (a*b) = sqMul (F a) (F b))
    (f : Op K n 1 →ₗ[K] Layer K (Fin n) 1) (g : Op K n j →ₗ[K] Layer K (Fin n) j)
    (hf : ∀ a, embedLayer (f a) = F a.val) (hg : ∀ a, embedLayer (g a) = F a.val) :
    finrank K g.range ≤ (finrank K f.range + j - 1).choose j := by
  obtain ⟨T, hT⟩ := width_surj F hmul f g hf hg
  simpa only [finrank_pi, Sym.card_sym_eq_choose, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_surjective hT

theorem width_zero_degree (w : ℕ) : (w + 0 - 1).choose 0 = 1 := Nat.choose_zero_right _

theorem width_zero (j : ℕ) (hj : 0 < j) : (0 + j - 1).choose j = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

/-- Cross-multiplied central bound, valid also for an odd board size. -/
theorem width_central (hn : 2 ≤ n) (hw : w ≤ n/2) :
    2 * (w + n/2 - 1).choose (n/2) ≤ n.choose (n/2) := by
  let r := n/2
  have hr : 0 < r := by unfold r; omega
  calc
    _ ≤ 2 * (2*r - 1).choose r := Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by unfold r; omega))
    _ = (2*r).choose r := by
      apply Nat.mul_right_cancel hr
      have h := Nat.choose_mul_succ_eq (2*r - 1) r
      rw [show 2*r - 1 + 1 = 2*r by omega, show 2*r - r = r by omega] at h
      rw [← h]
      ac_rfl
    _ ≤ _ := Nat.choose_le_choose _ (by unfold r; omega)

/-- Exact shifted comparison before dividing by the full layer size. -/
theorem width_shifted (hr : 2 ≤ r) (hw : w ≤ r) :
    2*(2*r-1) * (w+(r-1)-1).choose (r-1) ≤ (r+1) * (2*r).choose (r-1) ∧
    2*(r+1) ≤ 2*(2*r-1) := by
  refine ⟨?_, by omega⟩
  have h₁ := Nat.choose_mul_succ_eq (2*r-2) (r-1)
  have h₂ := Nat.choose_mul_succ_eq (2*r-1) (r-1)
  rw [show 2*r-2+1 = 2*r-1 by omega, show 2*r-1-(r-1) = r by omega] at h₁
  rw [show 2*r-1+1 = 2*r by omega, show 2*r-(r-1) = r+1 by omega] at h₂
  calc
    _ ≤ 2*(2*r-1) * (2*r-2).choose (r-1) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
    _ = 2 * ((2*r-2).choose (r-1) * (2*r-1)) := by ac_rfl
    _ = (2*r-1).choose (r-1) * (2*r) := by rw [h₁]; ac_rfl
    _ = _ := h₂.trans (mul_comm _ _)

end PermExit1
