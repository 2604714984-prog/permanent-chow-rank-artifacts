import PermExit1P1.TraceBounds
/-! Lemma 27. Fold the two projected trace bounds into the displayed
minimum. The estimate holds throughout the moment window. -/
noncomputable section
namespace Perm86.P1
open Real Module
set_option maxHeartbeats 1050000

theorem simple_price {N j : ℕ} {l v C : ℝ} (hl : 1 ≤ l) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 ≤ C) (τ : ℝ) : relativeError N j l C v τ ≤
    C * (v/N + alpha N j l * (beta N l ^ 2 + √l * τ^(1-1/l))) := by
  have a : 0 ≤ alpha N j l := by unfold alpha beta; positivity
  have h : v^(1-1/l) ≤ 1 :=
    rpow_le_one hv.1 hv.2 (sub_nonneg.mpr ((div_le_one (by linarith : 0 < l)).mpr hl))
  unfold relativeError
  rw [mul_add (alpha N j l) (beta N l ^ 2),←add_assoc]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) h))
      (mul_le_mul_of_nonneg_left (min_le_left ..) a)) hc

theorem complement_bound {n N j l : ℕ} {c w m : ℝ}
    (pos : 0 < c ∧ 0 < w ∧ 0 < m)
    (hn : (chosenPair 2 (by decide) c w m pos).2 ≤ n) (hm : MomentWindow n N j 2 l w m)
    (S : SpectralData N 2 j c) (W : Space N 2) (V : Space N j) (hw : S.Q.mulVecLin.range ≤ W) :
    let C := (chosenPair 2 (by decide) c w m pos).1
    let v := densityOf V
    let τ := meanMix (ortho V)
    v - C * (min v (1-v)/N + ((l:ℝ)/N)^2 +
      alpha N j l * (beta N l^2 + √l * τ^(1-1/(l:ℝ)))) ≤ densityOf (productSpace W V) := by
  intro C v τ
  have hc : 0 ≤ C := (chosenPairPos 2 (by decide) c w m pos).1.le
  have hl : 1 ≤ (l : ℝ) := by exact_mod_cast (show 1 ≤ l from le_trans (by decide : 1 ≤ 5) hm.2.2.2.2.1)
  have hv : v ∈ Set.Icc (0:ℝ) 1 := by
    have hd : 0 < (N.choose j:ℝ) := by
      exact_mod_cast Nat.choose_pos (show j ≤ N by have := hm.2.2.1; omega)
    refine ⟨by unfold v densityOf; positivity,(div_le_iff₀ hd).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast (show finrank ℂ V ≤ N.choose j by
      simpa only [finrank_pi,sliceCard] using Submodule.finrank_le V)
  obtain ⟨_,f,_,g⟩ := part1_4 2 (by decide) c w m pos n hn N j l hm.1 hm.2.1 hm.2.2.1 hm S W V hw
  rcases le_total v (1-v) with e|e
  · rw [min_eq_left e]
    apply le_trans _ f
    apply sub_le_sub_left
    exact (simple_price (N:=N) (j:=j) hl hv hc τ).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_add_of_nonneg_right (sq_nonneg _)) le_rfl) hc)
  · rw [min_eq_right e]
    have z : 1-v ∈ Set.Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr hv.2, sub_le_self _ hv.1⟩
    apply le_trans _ g
    rw [sub_sub]
    apply sub_le_sub_left
    refine (add_le_add (simple_price (N:=N) (j:=j) hl z hc τ) le_rfl).trans_eq ?_
    ring

end Perm86.P1
