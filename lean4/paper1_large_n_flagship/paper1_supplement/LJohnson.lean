import PermExit1P2.DModelJohnson

/-! Lemma 33. A uniform influence bound on all nontrivial central slices. -/

noncomputable section
namespace Paper1
open Finset Matrix Perm86.P1

/-- The spectral gap gives a changing swap without any lower bound on the
number of sites. A single changed word has mass at least 2^(-M) when m ≤ M. -/
theorem small_slice_influence {m s M : ℕ} (hs : s < m) (hm : m ≤ M)
    {f : ArrayAt m s} (hf : binary f) (hl : 0 < average f) (hu : average f < 1) :
    ∃ i j : Fin m, i ≠ j ∧ 1/(2:ℝ)^M ≤ influence f i j := by
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have pc : (0:ℝ) < m.choose s := by exact_mod_cast Nat.choose_pos hs.le
  have sq : f ⬝ᵥ f = ∑ S, f S := by
    refine sum_congr rfl fun S _ => ?_
    rcases hf S with e|e <;> simp [e]
  have var : (m:ℝ)*m.choose s*(average f*(1-average f)) =
      m*(f ⬝ᵥ f) - m*(∑ S, f S)^2/m.choose s := by
    rw [sq,average]
    field_simp
  have pos := mul_pos (mul_pos pm pc) (mul_pos hl (sub_pos.mpr hu))
  have change : ∃ i j : Fin m, ∃ S : Slice m s, f S ≠ f (sw i j S) := by
    by_contra! eq
    have zero (i j : Fin m) : diff f i j = 0 := by
      funext S
      exact sub_eq_zero.mpr (eq i j S)
    have energy := swapEnergy hs f f
    simp only [zero, zero_dotProduct, sum_const_zero] at energy
    linarith only [poincare hs.le f, energy, var, pos]
  obtain ⟨i,j,S,h⟩ := change
  have ne : i ≠ j := by
    rintro rfl
    have e : sw i i S = S := by ext; simp [sw,permute]
    exact h (congrArg f e.symm)
  refine ⟨i,j,ne,?_⟩
  rw [influenceEvent hf]
  have cap : (m.choose s:ℝ) ≤ (2:ℝ)^M := by
    exact_mod_cast (Nat.choose_le_two_pow m s).trans (Nat.pow_le_pow_right (by decide) hm)
  refine (one_div_le_one_div_of_le pc cap).trans (div_le_div_of_nonneg_right ?_ pc.le)
  exact_mod_cast (show 1 ≤ (univ.filter fun S => f S ≠ f (sw i j S)).card from
    card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

open Perm86.P2

/-- The lower bound depends only on ξ and C. The family is represented by
its indicator, and the directed exit probability uses the whole slice. -/
theorem transposition_influence {ξ C : ℝ} (hx : 0 < ξ) (hx' : ξ ≤ 1/2) (hc : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ s : ℕ,
      1/3 ≤ (s:ℝ)/m → (s:ℝ)/m ≤ 2/3 →
      ∀ f : Flags m → ℝ, (∀ S, f S = 0 ∨ f S = 1) →
      ξ ≤ Swap.rate m s f → Swap.rate m s f ≤ 1-ξ →
      Swap.beta m s f ≤ C/m → ∃ i j : Fin m, i ≠ j ∧ c ≤ Swap.influence s f i j := by
  obtain ⟨_,_,c,pc,M,_,law⟩ := johnsonBounds 0 ξ C ⟨hx,hx',hc⟩
  refine ⟨min c (1/(2:ℝ)^M),lt_min pc (by positivity),?_⟩
  intro m hm s lo hi f hf lower upper exit
  have pm : (0:ℝ) < m := by exact_mod_cast hm
  have h : 0 < s := by
    exact_mod_cast (show (0:ℝ) < s by linarith [(le_div_iff₀ pm).mp lo])
  have hs : s < m := by
    exact_mod_cast (show (s:ℝ) < m by linarith [(div_le_iff₀ pm).mp hi])
  let g := Bill.binaryLayer f s
  have hg : binary g := fun S => hf S.val
  have a : ξ ≤ average g := by rw [Bill.rateEq]; exact lower
  have b : average g ≤ 1-ξ := by rw [Bill.rateEq]; exact upper
  by_cases large : M ≤ m
  · have e : exitRate g ≤ C/m := by rw [Bill.exitEq f hf h hs]; exact exit
    obtain ⟨i,j,ne,u⟩ := (law m large s h hs lo hi).2 g hg a b e
    exact ⟨i,j,ne,((min_le_left _ _).trans u).trans_eq (Bill.influenceEq f s hf i j)⟩
  · obtain ⟨i,j,ne,u⟩ := small_slice_influence hs (le_of_not_ge large) hg
      (hx.trans_le a) (by linarith only [hx,b])
    exact ⟨i,j,ne,((min_le_right _ _).trans u).trans_eq (Bill.influenceEq f s hf i j)⟩

end Paper1
