module
public import PermAllN.Orbit

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

namespace Block
open Grid
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] {n : ℕ}
variable (H : I → SetN n)

theorem low [CharZero K] (rule : BoxRule K I) (o : I) (ev : ∀ i, i ≠ o → (H i).card % 2 = 0)
    (part : ∀ S : SetN n, ∑ i, (H i ∩ S).card = S.card)
    (k : ℕ) (hk : 2*k+2 ≤ n) (x : Sq K (Fin n))
    (hx : ∀ S : SetN n, x S ≠ 0 → S.card = k) (hz : sqMul (Q H K) x = 0) :
    x = 0 := by
  classical
  by_contra hne
  let good := fun d => ∃ a : I → ℕ, wt a = d ∧ ∃ S, prodU H K a univ x S ≠ 0
  let B := (Finset.range (n+1)).filter good
  have hn : B.Nonempty := by
    obtain ⟨S,hS⟩ := Function.ne_iff.mp hne
    exact ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), 0, by simp [wt], S,
      by rw [prod_zero]; exact hS⟩⟩
  obtain ⟨a,ha,S,hS⟩ := (mem_filter.mp (max'_mem B hn)).2
  have hs := degree H x k hx a univ S hS
  change S.card = k + wt a at hs
  have kill (b : I → ℕ) (hb : wt a < wt b) : prodU H K b univ x = 0 := by
    by_contra h
    obtain ⟨T,hT⟩ := Function.ne_iff.mp h
    have ht := degree H x k hx b univ T hT
    change T.card = k + wt b at ht
    have := card_finset_fin_le T
    have hmem : wt b ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega), b,rfl,T,hT⟩
    have := le_max' B _ hmem
    omega
  let f := fun b => if wt b = wt a then prodU H K b univ x S else 0
  have hfa : f a ≠ 0 := by simpa [f] using hS
  have height (b) (hb : f b ≠ 0) (i : I) : (b i:ℤ) ≤ weight (H i) S := by
    have he : wt b = wt a := by by_contra h; simp [f,h] at hb
    have hz' := kill (inc b i) (by rw [wt_inc,he]; omega)
    rw [advance, factor H K b _ i (mem_univ _), ← mul_assoc, ← pow_succ',
      mul_apply_eq_comp] at hz'
    apply (ladder (H i)).height (fun _ => True) (by simp) n
      (fun y _ j hj => nil _ y j hj) (b i) _ trivial hz' S
    simpa only [f, he, ite_true, factor H K b _ i (mem_univ _), mul_apply_eq_comp] using hb
  let l := fun i => (weight (H i) S).toNat
  have hw (i) : l i + (H i).card = 2*(H i ∩ S).card := by
    have := height a hfa i
    unfold l; unfold weight at this ⊢
    omega
  have he (i) (hi : i ≠ o) : l i % 2 = 0 := by
    have := hw i
    have := ev i hi
    omega
  have hf (b) (hb : f b ≠ 0) : b ≤ l := by
    intro i
    have := height b hb i
    change b i ≤ (weight (H i) S).toNat
    omega
  have hr (b) : ∑ i, f (inc (inc b i) i) = 0 := by
    by_cases h : wt b + 1 + 1 = wt a
    · simpa [f,h] using congrFun (recurrence H x hz b) S
    · simp [f,h]
  have hl := split_box rule o l he f hf hr a hfa
  have ht : ∑ i, (H i).card = n := by simpa using part univ
  have hsum := sum_congr (s₁ := univ) rfl (fun i _ => hw i)
  rw [sum_add_distrib, ht, ← mul_sum, part] at hsum
  change wt l + n = _ at hsum
  omega

end Block
end PermAllN
