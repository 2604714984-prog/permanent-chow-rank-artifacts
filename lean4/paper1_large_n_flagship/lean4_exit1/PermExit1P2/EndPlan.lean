module

public import PermExit1P2.ThreePlan

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

theorem spanUniform {r b C : ℝ} (hr : 0 < r) (hb : 0 < b) (hc : 0 < C) :
    ∃ s : SpanChoice, (1 ≤ s.L ∧ 1/3 < s.rate ∧ s.rate < 1/2 ∧ 0 < s.ζ ∧ s.ζ ≤ 1) ∧
      r*s.excess+C*√s.ζ < b/3 := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max 3 (36*r/b))
  obtain ⟨lo,hi⟩ := max_lt_iff.mp hL
  have hl : (0:ℝ) < L := by linarith
  have h₁ : 1 ≤ L := by exact_mod_cast (show (1:ℝ) ≤ L by linarith)
  let z := min 1 (b/(12*C))
  have hz : 0 < z := lt_min zero_lt_one (by positivity)
  have zz : z ≤ 1 := min_le_left _ _
  let s : SpanChoice := ⟨L,L/(2*(L:ℝ)+1),z^2⟩
  have he : s.excess = (4*(L:ℝ)+3)/L^2 := by
    dsimp only [s,SpanChoice.excess]
    field_simp
    ring
  refine ⟨s,⟨h₁,?_,?_,pow_pos hz _,pow_le_one₀ hz.le zz⟩,?_⟩
  · exact (lt_div_iff₀ (show 0 < 2*(L:ℝ)+1 by positivity)).mpr (by linarith)
  · exact (div_lt_iff₀ (show 0 < 2*(L:ℝ)+1 by positivity)).mpr (by linarith)
  · have a : s.excess ≤ 6/L := by
      rw [he,div_le_div_iff₀ (by positivity) hl]
      nlinarith
    have d : r*(6/L) < b/6 := by
      rw [← mul_div_assoc,div_lt_iff₀ hl]
      linarith only [(div_lt_iff₀ hb).mp hi]
    have g : z*(12*C) ≤ b := (le_div_iff₀ (by positivity : 0 < 12*C)).mp (min_le_right _ _)
    rw [show s.ζ = z^2 from rfl,Real.sqrt_sq hz.le]
    linarith [mul_le_mul_of_nonneg_left a hr.le]

theorem endUniform (p : ThreeStepPlan src) : ∃ e : EndPlan src, e.base = p := by
  let c := sam/2
  let d := c^2/16
  let k := 9/d
  let u := min (d/32) (c^2/(256*(16*k)^2))
  let γ := u/2
  have h : 0 < c := samHalfRange.1
  have hd : 0 < d := by unfold d; positivity
  have hk : 0 < k := by unfold k; positivity
  have hu : 0 < u := lt_min (by positivity) (by positivity)
  have hg : 0 < γ := half_pos hu
  let q := (src.tracePair 2 (γ/2) 16 4).1
  have hq : 0 < q := (src.tracePos 2 (γ/2) 16 4 (by decide) (by positivity)
    (by norm_num) (by norm_num)).1
  obtain ⟨s,hs,he⟩ := spanUniform p.read.2 (p.uniform p.N le_rfl).2.1
    (show 0 < 8*q by positivity)
  have hcut : 8/d < k := div_lt_div_of_pos_right (by norm_num) hd
  exact ⟨⟨p,⟨d,k,γ,q,8*q⟩,⟨rfl,hcut,hg,half_lt_self hu⟩,⟨rfl,le_rfl,hq⟩,s,hs,he⟩,rfl⟩

theorem extendFixedThree (p : FixedDegreePlan src 3 le_rfl) (hj : JohnsonNumbers src)
    (K M : ℝ) (hk : 0 < K) (hm : 1 ≤ M) :
    ∃ e : EndPlan src, e.base.three = p ∧
      ∀ n h, (e.base.four n h).constants.K = K ∧ (e.base.four n h).constants.mix = M := by
  obtain ⟨t,ht,h⟩ := threeUniform p hj K M hk hm
  obtain ⟨e,he⟩ := endUniform t
  refine ⟨e,he ▸ ht,?_⟩
  rw [he]
  exact h

