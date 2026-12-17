module

public import PermExit1P1.Truncation

@[expose] public section

open Finset Matrix Module
noncomputable section
namespace Perm86.P1


def JohnsonLaw (k₀ : ℕ) (ξ K₀ C c : ℝ) (m₁ : ℕ) : Prop :=
  ∀ N ≥ m₁, ∀ s : ℕ, 0 < s → s < N →
    1/3 ≤ (s:ℝ)/N → (s:ℝ)/N ≤ 2/3 →
    (∀ k ≤ min k₀ (min s (N-s)), ∀ g ∈ block N s k,
      fourth g / (N.choose s:ℝ) ≤ C * ((g ⬝ᵥ g)/(N.choose s:ℝ))^2) ∧
    ∀ f : ArrayAt N s, binary f → ξ ≤ average f → average f ≤ 1-ξ →
      exitRate f ≤ K₀/N → ∃ i j, i ≠ j ∧ c ≤ influence f i j

theorem johnsonBounds (k₀ : ℕ) (ξ K₀ : ℝ) (h : 0 < ξ ∧ ξ ≤ 1/2 ∧ 0 ≤ K₀) :
    ∃ C > 0, ∃ c > 0, ∃ m₁ ≥ 3, JohnsonLaw k₀ ξ K₀ C c m₁ := by
  have hv : 0 < ξ*(1-ξ) := mul_pos h.1 (by linarith [h.2.1])
  obtain ⟨K,hK⟩ := exists_nat_gt (3*K₀/(ξ*(1-ξ)))
  let c := ((1/((K:ℝ)+1)^2)/(1+360*(K:ℝ))^K)^2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨((1+360*(k₀:ℝ))^k₀)^2,by positivity,c,hc,6*K+6*k₀+3,by omega,?_⟩
  intro N hn s hs ht h1 h2
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hC : (0:ℝ) < N.choose s := by exact_mod_cast Nat.choose_pos ht.le
  rw [le_div_iff₀ hN] at h1
  rw [div_le_iff₀ hN] at h2
  have h1' : N ≤ 3*s := by exact_mod_cast (show (N:ℝ) ≤ 3*s by linarith)
  have h2' : 3*s ≤ 2*N := by exact_mod_cast (show 3*(s:ℝ) ≤ 2*N by linarith)
  refine ⟨fun k hk g hg => johnsonFourth k₀ (le_min_iff.mp hk).1 (by omega) h1' h2' hg,?_⟩
  intro f hf hl hu hexit
  by_contra! hsmall
  have hi (i j) : influence f i j ≤ c := by
    by_cases he : i = j
    · subst j
      have eq (S : Slice N s) : sw i i S = S := by
        ext a
        simp [sw,permute]
      simp [influence,dotProduct,diff,eq,hc.le]
    exact (hsmall i j he).le
  have cap := varianceCap hf ht h1' h2' (by omega : 6*K ≤ N) hi
  have ht' : (s:ℝ) ≤ N := by exact_mod_cast ht.le
  have hd : dirichlet f ≤ K₀ * ((N:ℝ)*N.choose s) := by
    rw [exitIdentity f ht hs]
    have hk := h.2.2
    calc
      _ ≤ (K₀/N) * N * (N:ℝ) * N.choose s := by
        have hsub : 0 ≤ (N:ℝ)-s := by linarith
        have hsub' : (N:ℝ)-s ≤ N := by simp
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul hexit ht' (by positivity) (by positivity)) hsub' hsub
            (by positivity)) hC.le
      _ = _ := by field_simp
  have hvar : ξ*(1-ξ) ≤ average f * (1-average f) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have hs' : 3/((K:ℝ)+1)*K₀ < ξ*(1-ξ) := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hv] at hK
    linarith
  have ha := cap.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have hm := mul_lt_mul_of_pos_left (hs'.trans_le hvar) (mul_pos hN hC)
  linarith

def chosenTriple (k₀ : ℕ) (ξ K₀ : ℝ) (h : 0 < ξ ∧ ξ ≤ 1/2 ∧ 0 ≤ K₀) : ℝ × ℝ × ℕ :=
  let w := johnsonBounds k₀ ξ K₀ h
  let v := w.choose_spec.2
  (w.choose,v.choose,v.choose_spec.2.choose)

theorem part1_5 (k₀ : ℕ) (ξ K₀ : ℝ) (h : 0 < ξ ∧ ξ ≤ 1/2 ∧ 0 ≤ K₀) :
    let w := chosenTriple k₀ ξ K₀ h
    0 < w.1 ∧ 0 < w.2.1 ∧ 3 ≤ w.2.2 ∧ JohnsonLaw k₀ ξ K₀ w.1 w.2.1 w.2.2 := by
  have hw := (johnsonBounds k₀ ξ K₀ h).choose_spec
  exact ⟨hw.1,hw.2.choose_spec.1,hw.2.choose_spec.2.choose_spec⟩

end Perm86.P1
