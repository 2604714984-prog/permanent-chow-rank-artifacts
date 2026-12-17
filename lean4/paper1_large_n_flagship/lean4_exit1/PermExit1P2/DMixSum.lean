module

public import PermExit1P2.DMixNode
public import PermExit1P2.DMixTail
public import PermExit1P2.DFold
public import PermExit1P2.DModelFee

@[expose] public section
noncomputable section
namespace Perm86.P2.DMix
open Real Finset Module Submodule
open Initial
universe u
variable {K : Type u} [Field K] [CharZero K] {n b d t : ℕ} {c : ℝ}
  {L : Parent K n} {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
  {r : History n}

theorem zeroAverage (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (Y : Space K n A.s) (hr : r ∈ orders n t) (ht : t ≤ horizon n) :
    answers A Y r (fun v => v.level 0) = density Y := by
  induction t generalizing r with
  | zero =>
    obtain rfl : r = [] := by simpa [orders] using hr
    rw [answers]
    change (start A Y).level 0 = _
    simp [start,Cursor.level,Cursor.m,Cursor.occupation,layers,density]
  | succ k ih =>
    obtain ⟨u,hu,o⟩ := mem_biUnion.mp hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp o
    rw [answerStep,← ih hu (by omega)]
    have g (v : Cursor K n A.s) (hv : Regular A u.toFinset v) :
        branch i (fun x => x.level 0) v = v.level 0 := by
      obtain ⟨a,d,_⟩ := hv.range p (by rw [(ordered u hu).2.2.1];omega)
      have x : i ∉ v.R := by rw [hv.1];exact mem_compl.mp hi
      obtain ⟨y,z⟩ := moveLevel v i x (by omega) 0
      dsimp only [branch,Cursor.fraction]
      rw [y,z]
      simpa only [localGap,Nat.cast_zero,add_zero] using v.weighted i 0 (by omega) (by omega)
    exact le_antisymm (answerMono p laws hu (by omega) (fun v hv => (g v hv).le))
      (answerMono p laws hu (by omega) (fun v hv => (g v hv).ge))

theorem levelAverage (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (Y : Space K n A.s) (hr : r ∈ orders n t) (ht : t ≤ horizon n)
    (h : FourCaps A Y b c t r) :
    answers A Y r (fun v => v.level b) ≤ density Y + 8*pot A Y b c 0 := by
  rw [← zeroAverage p laws Y hr ht,← sub_le_iff_le_add',← expectSub]
  exact (answerMono p laws hr ht (G:=absGap b) (fun _ _ => le_abs_self _)).trans h.2.2.1

theorem averagedFee (A : LocalInput I L n2) (Y : Space K n A.s) (r : History n)
    (l b t : ℕ) (y C R : ℝ) :
    answers A Y r (fun v =>
        R*Bill.fee n l y (v.level b) (2*localMix b v)+C+bad t v) =
      R*Bill.fee n l y (answers A Y r (fun v => v.level b))
        (2*answers A Y r (localMix b))+C+answers A Y r (bad t) := by
  simp only [Bill.fee,expectAdd,expectScale,answerConst]

set_option maxHeartbeats 600000 in
theorem summed (p : PrefixScale n b c) (w : prefixRoom n b c)
    (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Starting.Rings K) (f : ∀ j, Tiny.coefficients I j)
    (Y : Space K n A.s) (Z : Space K n (A.s+b+d)) (hr : r ∈ orders n t)
    (ht : t ≤ horizon n) (h : FourCaps A Y b c t r) (small : 6*(↑(b+d):ℝ) < n)
    (h1 : 2*t*Physical.ratio n (b+d) ≤ 1) (h2 : Physical.drift n d*(16*t) ≤ 1/8)
    (l : ℕ) (y C R : ℝ) (hy : density Y ≤ y) (hc : 0 ≤ C) (hR : 0 ≤ R)
    (lower : ∀ v, Regular A r.toFinset v → ∀ a, v.pieces b = Tall.path (layers A Y b) a r →
      bad t v = 0 → v.level b-(R*Bill.fee n l y (v.level b) (2*localMix b v)+C) ≤
        Physical.out v (b+d) (Tall.path Z a r)) :
    let Δ := pot A Y b c 0
    ∃ v τ : ℝ, v ≤ y+8*Δ ∧ τ ≤ 3840*power n 1 20*Δ ∧
      density (layers A Y b)-density Z ≤
        2*(R*Bill.fee n l y v τ+C+answers A Y r (bad t)+Δ/8) := by
  intro Δ
  let F (v : Cursor K n A.s) := R*Bill.fee n l y (v.level b) (2*localMix b v)+C+bad t v
  have hfee (v : Cursor K n A.s) : 0 ≤ R*Bill.fee n l y (v.level b) (2*localMix b v)+C := by
    have a : 0 ≤ y := (show 0 ≤ density Y by unfold density dim;positivity).trans hy
    have e : 0 ≤ v.level b := by unfold Cursor.level dim;positivity
    have g : 0 ≤ localMix b v := div_nonneg (sum_nonneg fun _ _ => tau_nonneg _ _) (by positivity)
    obtain ⟨u,k⟩ := Bill.nonneg (show 1 ≤ n by omega) l
    unfold Bill.fee
    positivity
  have pos (v : Cursor K n A.s) (_ : Regular A r.toFinset v) : 0 ≤ F v :=
    add_nonneg (hfee _) (by unfold bad;split <;> norm_num)
  have bound : ∀ v, Regular A r.toFinset v → ∀ a, v.pieces b = Tall.path (layers A Y b) a r →
      v.level b-F v ≤ Physical.out v (b+d) (Tall.path Z a r) := by
    intro v hv a g
    unfold F
    by_cases e : bad t v = 0
    · rw [e,add_zero]
      exact lower v hv a g e
    have r₁ : bad t v = 1 := by unfold bad at e ⊢;split <;> simp_all
    have h₁ := hv.cap b (by have := (hv.range p (by rw [(ordered r hr).2.2.1];omega)).2.1;omega)
    apply le_trans _ (show 0 ≤ Physical.out v (b+d) (Tall.path Z a r) by unfold Physical.out dim;positivity)
    linarith only [h₁.2,hfee v,r₁]
  have d₀ : 0 ≤ Δ := firstPos p laws _
  have r₀ : 0 ≤ Physical.drift n d := by unfold Physical.drift;positivity
  have hp := mul_nonneg r₀ (pathPos p laws Y hr ht)
  have pull := Physical.foldPath p w laws small Z hr ht h1 F pos bound
  refine ⟨answers A Y r (fun v => v.level b),2*answers A Y r (localMix b),
    (levelAverage p laws Y hr ht h).trans (add_le_add hy le_rfl),
    by linarith only [firstBudget p w cols laws alg f hr ht h],?_⟩
  have a : Physical.factor n (b+d) t ≤ 2 := by unfold Physical.factor;linarith
  apply (pull.trans (mul_le_mul_of_nonneg_right a
    (add_nonneg (answerPos p laws hr ht pos) hp))).trans
  unfold F
  rw [averagedFee]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left h.2.2.2 r₀).trans
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h2 d₀).trans_eq (by ring)

end Perm86.P2.DMix
