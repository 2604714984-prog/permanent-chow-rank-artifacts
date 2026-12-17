module

public import PermExit1P2.FourPlan

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

theorem samHalfRange : 0 < sam/2 ∧ sam/2 < 1/100 := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 6 ≤ 16001 by decide)
  have a := inv_anti₀ (by norm_num : (0:ℝ) < 2^6) h
  unfold sam
  rw [zpow_neg,zpow_ofNat]
  exact ⟨by positivity, (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 2)).trans_lt (by norm_num)⟩

theorem threeUniform (p : FixedDegreePlan src 3 le_rfl) (hj : JohnsonNumbers src)
    (K M : ℝ) (hk : 0 < K) (hm : 1 ≤ M) :
    ∃ e : ThreeStepPlan src, e.three = p ∧
      ∀ n h, (e.four n h).constants.K = K ∧ (e.four n h).constants.mix = M := by
  let v := p.fine p.N le_rfl
  let x := min (1/4) (exp (-v.root))
  have hx : 0 < x := lt_min (by norm_num) (exp_pos _)
  have hx' : x ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hv : 0 < v.caps.K := by linarith [v.positive.2.2.1,v.positive.2.2.2.2.2]
  obtain ⟨c,a,b,N,h⟩ := fourUniform hj hx hx' samHalfRange.1 samHalfRange.2 hv K M hk hm
  choose f hf using h
  let t := max p.N N
  let g := fun n (hn : t ≤ n) => f n ((le_max_right _ _).trans hn)
  have he : ∀ n hn, (g n hn).constants = c := fun _ _ => hf _ _
  have hg : 0 < c.gap := (he t le_rfl) ▸ (g t le_rfl).transfer.2.2.1
  let caps : ThreeCaps := ⟨v.root,x,v.caps.K,c.gap,2*v.caps.K/3⟩
  refine ⟨⟨p,caps,⟨rfl,v.rootBound,hx,le_rfl⟩,t,le_max_left _ _,g,?_,
    ⟨rfl,show 0 < 2*v.caps.K/3 by positivity⟩,rfl⟩,rfl,?_⟩
  · intro n hn
    exact ⟨(he n hn).trans (he t le_rfl).symm,hg,(congrArg FourConstants.gap (he n hn)).ge⟩
  · intro n hn
    change (g n hn).constants.K = K ∧ (g n hn).constants.mix = M
    rw [he n hn]
    exact ⟨a,b⟩

