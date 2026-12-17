module

public import PermExit1P2.HeadSample

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable {x : ℝ}

theorem SampleScale.coverTail (a : SampleScale n x) (k : ℕ) (hk : window n k) :
    binEvent n a.rates.y (⌊a.rates.q*n⌋₊ < ·) ≤ a.tail := by
  let f := fun i => sampleFailure n i a.rates.y a.rates.q a.rates.ε
  have b : BddAbove {v | ∃ i, window n i ∧ v = f i} := by
    apply ((finite_toSet (range (n+1))).image f).bddAbove.mono
    rintro _ ⟨i,hi,rfl⟩
    have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := a.head.1;omega)
    have h : (i:ℝ) ≤ n := (div_le_one hn).mp
      ((a.head.2 i hi).2.1.trans (by norm_num))
    exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast h)),rfl⟩
  refine le_trans (b:=f k) ?_ (le_csSup b ⟨k,hk,rfl⟩)
  unfold f sampleFailure
  dsimp only
  apply le_add_of_nonneg_left
  apply add_nonneg
  · apply sum_nonneg
    intro l _
    apply urnPositive
    intro j
    split <;> norm_num
  · apply urnPositive
    intro j
    split <;> norm_num

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}

theorem raisedEncounter (a : SampleScale n x) (laws : ColumnLaws I L)
    (small : A.B < power n (-1) 8) :
    bernOver univ a.rates.y (dependentEvent L) ≤ a.bad := by
  let k := n-A.heads 0
  have hk : window n k := A.headWindow 0
  have h := (a.head.2 k hk).2.2.2
  obtain ⟨hx,hxy,hyq,hq,hε,_⟩ := a.order
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have le : ⌊a.rates.q*n⌋₊ ≤ A.heads 0 := by
    apply Nat.floor_le_of_le
    have g : 0 ≤ 1-(k:ℝ)/n := by linarith [(a.head.2 k hk).2.1]
    have e := h.le.trans (mul_le_of_le_one_left g (by linarith))
    have u := mul_le_mul_of_nonneg_right e hn.le
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hn.ne'] at u
    unfold k at u
    rw [Nat.cast_sub (A.head_le 0)] at u
    linarith
  exact (depBernUpper L (le.trans (A.head_le 0)) (hx.trans hxy).le
    (by linarith : a.rates.y ≤ 1)).trans (add_le_add
      ((headEncounter A laws a le).trans (by linarith : 8*A.B ≤ 8*power n (-1) 8))
      (a.coverTail k hk))

theorem firstAlternative (a : SampleScale n x) (A : LocalInput I L n2)
    (laws : ColumnLaws I L) :
    (∀ T : Finset (Fin n), T.card ≤ n/4 → nullity L T = 0) ∨
    bernOver univ (1/256) (dependentEvent L) ≤ 18*A.B := by
  refine (depDichotomy L n2).imp_right fun g => ?_
  have h := (a.head.2 _ (A.headWindow 0)).2.1
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [div_le_iff₀ hn,Nat.cast_sub (A.head_le 0)] at h
  have ha : (n:ℝ) ≤ 4*A.heads 0 := by linarith
  have he : n ≤ 4*A.heads 0 := by exact_mod_cast ha
  linarith only [g,headEncounter A laws a (show n/4 ≤ A.heads 0 by omega),A.headNonneg]

theorem samQuarter : sam ≤ 1/4 := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2 ≤ 16001 by decide)
  unfold sam
  rw [zpow_neg,zpow_ofNat]
  simpa only [show (2:ℝ)^2 = 4 by norm_num,one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 2^2) h

theorem fixedFromHeads (a : SampleScale n x) (laws : ColumnLaws I L)
    (small : A.B < power n (-1) 8) :
    totalMean L ∅ ⌊sam*n⌋₊ ≤ A.B*(n:ℝ)^(-100:ℤ) ∧
    ∀ S : Finset (Fin n), sam*S.card/2 ≤ dim (slotSpan L S) := by
  rcases firstAlternative a A laws with h|h
  · let M := ⌊sam*n⌋₊
    have p : 0 ≤ sam := by unfold sam;positivity
    have a₁ : 1 ≤ M := a.sample.1
    have a₂ : (M:ℝ) ≤ sam*n := Nat.floor_le (by positivity)
    have a₃ : 4*(M:ℝ) ≤ n := by
      linarith [mul_le_mul_of_nonneg_right samQuarter (Nat.cast_nonneg (α:=ℝ) n)]
    have hM : M ≤ n/4 := by
      have : 4*M ≤ n := by exact_mod_cast a₃
      omega
    constructor
    · have e : totalMean L ∅ M = 0 := by
        unfold totalMean fixedMean
        rw [sum_eq_zero,zero_div]
        intro T ht
        rw [empty_union,h T ((mem_powersetCard.mp ht).2.le.trans hM)]
      rw [e]
      exact mul_nonneg A.headNonneg (by positivity)
    intro S
    obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (min_le_left S.card M)
    have u := h T (hc.le.trans ((min_le_right _ _).trans hM))
    have d : dim (slotSpan L T) ≤ dim (slotSpan L S) :=
      dim_mono (span_mono (Set.image_mono ht))
    unfold nullity at u
    rw [hc,Nat.cast_min] at u
    apply le_trans _ d
    rw [← sub_eq_zero.mp u,le_min_iff]
    have hc' : (S.card:ℝ) ≤ n := by exact_mod_cast (show S.card ≤ n by simpa using card_le_univ S)
    have hm : (1:ℝ) ≤ M := by exact_mod_cast a₁
    have hm' : sam*n < (M:ℝ)+1 := Nat.lt_floor_add_one _
    constructor
    · linarith [mul_le_mul_of_nonneg_right samQuarter (Nat.cast_nonneg (α:=ℝ) S.card)]
    · linarith [mul_le_mul_of_nonneg_left hc' p]
  exact ⟨smallFixedLoss a L ⟨A.headNonneg,small.le⟩ h,smallWidth a small h⟩

variable {B : StrictMax A} {src : P2NumericInterface} {e : EndPlan src}

theorem part2_4 (r : TreeScale n e) (tree : ReadTree A B r.config)
    (columns : ColumnLaws I L) (laws : P2SliceInterface A)
    (b : ℕ) (hb : b=3 ∨ b=e.span.L+3)
    (cap₃ : tree.root.shifted 3 ≤ r.threeFine.caps.K/n)
    (cap : b=e.span.L+3 → tree.root.shifted (e.span.L+3) ≤ r.longFine.caps.K/n) :
    CylinderLaw tree ∧ LivePinLaw r L ∧
    (b=3 → TableLaw tree r.threeFine) ∧ (b=e.span.L+3 → TableLaw tree r.longFine) := by
  have a := (fixedFromHeads r.raised columns B.small).1
  exact everyTableWithRoots r tree laws b hb
    ⟨rootFromFixed tree laws a r.threeFine,cap₃⟩
    (fun he => ⟨rootFromFixed tree laws a r.longFine,cap he⟩)
