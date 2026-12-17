module

public import PermExit1P2.Completion

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

universe u
variable {K : Type u} [Field K] {n s : ℕ}

def atypical (m u k : ℕ) (x : ℝ) (z : ℕ) : ℝ :=
  if x ≤ |(z:ℝ)-k*u/(m:ℝ)| then 1 else 0

def readFailure (x : ℝ) (v : Cursor K n s) :=
  atypical n s v.R.card x v.hits.card

def leafFailure (x : ℝ) (J : Cursor K n s → Finset (Fin n)) (v : Cursor K n s)
    (W : Finset (Fin n)) :=
  atypical v.m v.occupation (J v).card x (W ∩ J v).card

theorem leafGiven (x : ℝ) (J : Cursor K n s → Finset (Fin n)) (v : Cursor K n s)
    (sub : J v ⊆ v.Rᶜ) (lo : (J v).card ≤ v.occupation) (hi : v.occupation+(J v).card ≤ v.m) :
    conditionalMean (leafFailure x J) v = deviation v.m v.occupation (J v).card x := by
  have e : v.Rᶜ.card = v.m := by rw [card_compl,Fintype.card_fin];rfl
  have a := fixedRestrict v.Rᶜ (J v) sub v.occupation lo (e.symm ▸ hi)
    (atypical v.m v.occupation (J v).card x)
  rw [e] at a
  apply Eq.trans _ a
  apply fixedCongr
  intro T _
  have h : (v.hits ∪ T) ∩ J v = T ∩ J v := by
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun h => ⟨h.1.resolve_left (fun d => mem_compl.mp (sub h.2) (v.subset d)),h.2⟩,
      fun h => ⟨Or.inr h.1,h.2⟩⟩
  simp only [leafFailure,h]

theorem Flow.sumMean (w : Flow K n s) (t T : ℕ) (f : ℕ → Cursor K n s → ℝ) :
    w.mean t (fun v => ∑ i ∈ range T, f i v) = ∑ i ∈ range T, w.mean t (f i) := by
  induction T with
  | zero => simp [Flow.const]
  | succ T ih =>
    simp only [sum_range_succ]
    have h := w.affine t (fun v => ∑ i ∈ range T, f i v) (f T) 1 1 0
    simpa only [one_mul,add_zero,ih] using h

theorem readEnvelope (x : ℝ) (hx : 0 < x) (v : Cursor K n s)
    (T : ℕ) (ht : v.R.card ≤ T) :
    readFailure x v ≤ ∑ i ∈ range T, fillValue (i+1) (atypical n s (i+1) x) v := by
  have h : ∀ i ∈ range T, 0 ≤ fillValue (i+1) (atypical n s (i+1) x) v :=
    fun i _ => fillNonneg _ _ (by intro j;unfold atypical;split <;> norm_num) _
  by_cases hz : v.R.card = 0
  · have he : v.hits.card = 0 := by have := card_le_card v.subset;omega
    simpa only [readFailure,atypical,hz,he,Nat.cast_zero,zero_mul,zero_div,sub_zero,abs_zero,
      ite_eq_right hx.not_ge] using sum_nonneg h
  · have a := single_le_sum h (show v.R.card-1 ∈ range T from mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ v.R.card),fillValue,ite_eq_left le_rfl,Nat.sub_self,
        hyperMean,urn,add_zero] at a
    exact a

variable [CharZero K] {L : Parent K n} {n2 : 2 ≤ n} {I : P2BridgeInterface K n}
    {A : LocalInput I L n2} {B : StrictMax A} {src : P2NumericInterface}
    {e : EndPlan src} {r : ReturnScale n e}

theorem terminalRead (r : ReturnScale n e) (tree : ReadTree A B r.quad.sel.tree.config)
    (laws : P2SliceInterface A) (ξ : Flags n) (t : ℕ) (ht : t ≤ r.quad.T) :
    let w := tree.flow ξ
    fixedMean univ (fun W => readFailure (power n 2 3) (w.follow W t)) A.s ≤
      r.quad.T * (2*exp (-2*power n 4 3/(max r.quad.T r.quad.hMax:ℕ))) := by
  let w := tree.flow ξ
  let x := power n 2 3
  have hn : 0 < n := by omega
  have h : w.valid 3 r.quad.T := tree.validFlow laws ξ (by decide) (by omega)
  have ht' : r.quad.T ≤ n := by
    have he : 2*r.quad.T ≤ n := r.quad.size.1
    omega
  let F := fun k => fillValue (k+1) (atypical n A.s (k+1) x) (K:=K) (s:=A.s) (n:=n)
  let C := 2*exp (-2*power n 4 3/(max r.quad.T r.quad.hMax:ℕ))
  dsimp only
  rw [tree.answerLaw ξ h t ht]
  have h₁ : w.mean t (readFailure x) ≤ w.mean t (fun v => ∑ i ∈ range r.quad.T, F i v) := by
    apply h.mono ht
    intro v hv
    have a := w.reachedTime (by simp [w,ReadTree.flow,ReadTree.root]) hv
    exact readEnvelope _ (by unfold x power; positivity) _ _ (by omega)
  apply h₁.trans
  rw [Flow.sumMean]
  apply le_trans (b:=∑ _i ∈ range r.quad.T, C)
  · apply sum_le_sum
    intro i hi
    have a := h.fillBound (i+1) (atypical n A.s (i+1) x)
      (by intro j; unfold atypical; split <;> norm_num) ht
    have hs := A.valid.1
    apply a.trans
    have h₀ : i+1 ≤ r.quad.T := mem_range.mp hi
    have g : deviation n A.s (i+1) x ≤ C :=
      boundedDeviation hn hn (by omega) (h₀.trans ht') (h₀.trans (le_max_left _ _))
    simpa [w,ReadTree.flow,ReadTree.root,fillValue,Cursor.m,Cursor.occupation,atypical,deviation] using g
  · rw [sum_const,card_range,nsmul_eq_mul]

/-- 末叶的集合可以依赖全部已见历史，但不能依赖余位的补全。 -/
theorem terminalLeaf (r : ReturnScale n e) (tree : ReadTree A B r.quad.sel.tree.config)
    (laws : P2SliceInterface A) (ξ : Flags n) (t : ℕ) (ht : t ≤ r.quad.T)
    (J : Cursor K n A.s → Finset (Fin n))
    (sites : ∀ v, (tree.flow ξ).reached t v → J v ⊆ v.Rᶜ ∧ (J v).card ≤ r.quad.hMax) :
    fixedMean univ (fun W => leafFailure (power n 2 3) J ((tree.flow ξ).follow W t) W) A.s ≤
      2*exp (-2*power n 4 3/(max r.quad.T r.quad.hMax:ℕ)) := by
  let w := tree.flow ξ
  have h : w.valid 3 r.quad.T := tree.validFlow laws ξ (by decide) (by omega)
  let C := 2*exp (-2*power n 4 3/(max r.quad.T r.quad.hMax:ℕ))
  let f := leafFailure (power n 2 3) J
  have g : fixedMean univ (fun W => f (w.follow W t) W) A.s = w.mean t (conditionalMean f) := by
    simpa only [conditionalMean,w,ReadTree.flow,ReadTree.root,Cursor.occupation,compl_empty,
      empty_union,card_empty,Nat.sub_zero] using h.disintegrate t ht f
  refine g.trans_le ((h.mono ht _ (fun _ => C) ?_).trans_eq (w.const t C))
  intro v hv
  obtain ⟨a,d⟩ := sites v hv
  obtain ⟨_,hh⟩ := w.reachedTime (by simp [w,ReadTree.flow,ReadTree.root]) hv
  have hl : v.R.card ≤ r.quad.T := by omega
  have hz := (r.quad.sel.tree.reserveSpan A.valid.2 hl (card_le_card v.subset)
    (b:=3) (by omega)).2.2.1
  have hw : reachable n r.quad.T v.m v.occupation :=
    ⟨v.R.card,A.s,v.hits.card,hl,A.valid.2,card_le_card v.subset,v.remaining,
      Nat.sub_add_cancel hz.le⟩
  obtain ⟨hh₁,hh₂,_⟩ := r.quad.room _ _ hw
  change r.quad.hMax+2 ≤ v.occupation at hh₁
  change r.quad.hMax+2+v.occupation ≤ v.m at hh₂
  unfold f
  rw [leafGiven _ _ v a (by omega) (by omega)]
  exact boundedDeviation (by omega) (by omega) (by omega) (by omega) (d.trans (le_max_right _ _))

theorem terminalException (r : ReturnScale n e) (tree : ReadTree A B r.quad.sel.tree.config)
    (laws : P2SliceInterface A) (ξ : Flags n) (t : ℕ) (ht : t ≤ r.quad.T)
    (J : Cursor K n A.s → Finset (Fin n))
    (sites : ∀ v, (tree.flow ξ).reached t v → J v ⊆ v.Rᶜ ∧ (J v).card ≤ r.quad.hMax) :
    fixedMean univ (fun W =>
      let v := (tree.flow ξ).follow W t
      max (readFailure (power n 2 3) v) (leafFailure (power n 2 3) J v W)) A.s ≤ r.exception := by
  have a := terminalRead r tree laws ξ t ht
  have b := terminalLeaf r tree laws ξ t ht J sites
  dsimp only at a
  apply le_trans _ ((add_le_add a b).trans_eq (by unfold ReturnScale.exception tailCap;ring))
  unfold fixedMean
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro W _
  dsimp only
  apply max_le
  · apply le_add_of_nonneg_right
    unfold leafFailure atypical
    split <;> norm_num
  · apply le_add_of_nonneg_left
    unfold readFailure atypical
    split <;> norm_num
