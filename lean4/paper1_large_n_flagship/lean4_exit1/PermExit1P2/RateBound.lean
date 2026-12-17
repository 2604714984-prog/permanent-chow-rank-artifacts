module

public import PermExit1P2.SmallRoot

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

universe u
variable {K : Type u} [Field K] {n : ℕ} {x : ℝ}

theorem fixedBelow (a : SampleScale n x) (L : Parent K n)
    (encounter : bernOver univ a.rates.y (dependentEvent L) ≤ a.bad) :
    forcedMean L ∅ x ≤ a.error := by
  let y := a.rates.y
  let u := log (y/x)
  obtain ⟨hp,hxy,hq,h₁,h₂,_⟩ := a.order
  have hi : y < 1 := by unfold y; linarith
  have hy : 0 < y := hp.trans hxy
  have hu : 0 < u := Real.log_pos ((one_lt_div hp).mpr hxy)
  have rate : x ≤ y*exp (-u) := by
    unfold u
    rw [exp_neg,exp_log (by positivity)]
    exact le_of_eq (by field_simp)
  have g := smallerRate univ (nullity L) ⟨hy.le,hi.le⟩ ⟨hp.le,hxy.le.trans hi.le⟩
    hu.le rate (nullityJump L)
  have h : 1 ≤ bernOver univ y (dependentEvent L)+
      bernOver univ y (fun T => exp (-u*nullity L T)) := by
    rw [← bernAdd]
    apply (bernConst univ y 1).ge.trans (bernMono _ hy.le hi.le ?_)
    intro T _
    unfold dependentEvent
    split
    · exact le_add_of_nonneg_right (exp_pos _).le
    · next hn =>
      rw [le_antisymm (le_of_not_gt hn) (nullityNonneg _ _),mul_zero,exp_zero,zero_add]
  have he : 0 < 1-a.bad := sub_pos.mpr a.positive.2
  have hl : 1-a.bad ≤ exp (-u * bernOver univ x (nullity L)) := by
    change bernOver univ y (dependentEvent L) ≤ a.bad at encounter
    linarith
  have hc := Real.log_le_log he hl
  rw [log_exp] at hc
  have d := Real.log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [log_inv] at d
  have hg : (1-a.bad)⁻¹-1 = a.bad/(1-a.bad) := by field_simp;ring
  have hu' : forcedMean L ∅ x = bernOver univ x (nullity L) := by
    simp [forcedMean,bernWeight,bernOver]
  rw [hu']
  change _ ≤ a.bad/((1-a.bad)*u)
  rw [← div_div,le_div_iff₀ hu]
  linarith

theorem fixedAndForced (a : SampleScale n x) (L : Parent K n)
    (encounter : bernOver univ a.rates.y (dependentEvent L) ≤ a.bad) :
    forcedMean L ∅ x ≤ a.error ∧
      ∀ R : Finset (Fin n), forcedMean L R x ≤ (x^R.card)⁻¹*a.error := by
  have h := fixedBelow a L encounter
  exact ⟨h,sampleForced a L h⟩

theorem nullityMono (L : Parent K n) {U V : Finset (Fin n)} (h : U ⊆ V) :
    nullity L U ≤ nullity L V := by
  rw [← union_sdiff_of_subset h]
  generalize V \ U = W
  induction W using Finset.induction_on with
  | empty => simp
  | @insert i W _ ih =>
    rw [union_insert]
    exact ih.trans (nullityInsert _ _ _)

theorem restrictedWidth (L : Parent K n) (S : Finset (Fin n)) {p : ℝ}
    (h : p ∈ Set.Icc (0:ℝ) 1) :
    p*S.card ≤ dim (slotSpan L S)+forcedMean L ∅ p := by
  have g : bernOver S p (fun T => (T.card:ℝ)) ≤
      bernOver S p (fun T => dim (slotSpan L S)+nullity L T) := by
    apply bernMono S h.1 h.2
    intro T ht
    have a : slotSpan L T ≤ slotSpan L S := Submodule.span_mono
      (Set.image_mono (show (T:Set (Fin n)) ⊆ (S:Set (Fin n)) from ht))
    unfold nullity
    linarith [dim_mono a]
  rw [bernSize,bernAdd,bernConst] at g
  have a : ∀ W : Finset (Fin n), bernOver S p (nullity L) ≤ bernOver (S ∪ W) p (nullity L) := by
    intro W
    induction W using Finset.induction_on with
    | empty => simp
    | @insert i W _ ih =>
      rw [union_insert]
      by_cases hi : i ∈ S ∪ W
      · rwa [insert_eq_of_mem hi]
      rw [bernInsert hi]
      have d : bernOver (S ∪ W) p (nullity L) ≤ bernOver (S ∪ W) p (fun T => nullity L (insert i T)) :=
        bernMono _ h.1 h.2 (fun _ _ => nullityInsert _ _ _)
      linarith only [ih,mul_le_mul_of_nonneg_left d h.1]
  have e : forcedMean L ∅ p = bernOver univ p (nullity L) := by
    simp [forcedMean,bernWeight,bernOver]
  rw [e]
  exact g.trans (add_le_add le_rfl (by simpa using a univ))

variable [CharZero K] {L : Parent K n} {n2 : 2 ≤ n} {I : P2BridgeInterface K n}
    {A : LocalInput I L n2}

theorem smallWidth (a : SampleScale n x) (small : A.B < power n (-1) 8)
    (encounter : bernOver univ (1/256) (dependentEvent L) ≤ 18*A.B)
    (S : Finset (Fin n)) : sam*S.card/2 ≤ dim (slotSpan L S) := by
  obtain h | h := S.eq_empty_or_nonempty
  · subst S
    simp only [card_empty,Nat.cast_zero,mul_zero,zero_div]
    unfold dim
    positivity
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 1 ≤ sam*n := by
    simpa using (Nat.le_floor_iff (by unfold sam; positivity : 0 ≤ sam*n)).mp a.sample.1
  have he := (smallBernMean a L ⟨A.headNonneg,small.le⟩ encounter).trans (A.smallError small)
  have d : 1/(n:ℝ) ≤ sam := (div_le_iff₀ hn).mpr ha
  have h₁ : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr h
  have e := mul_le_mul_of_nonneg_left h₁ (by unfold sam; positivity : 0 ≤ sam)
  linarith only [he,d,e,restrictedWidth L S doubleSam, doubleSam.1]

theorem smallSampling (a : SampleScale n x) (small : A.B < power n (-1) 8)
    (first : bernOver univ (1/256) (dependentEvent L) ≤ 18*A.B)
    (raised : bernOver univ a.rates.y (dependentEvent L) ≤ a.bad) :
    totalMean L ∅ ⌊sam*n⌋₊ ≤ A.B*(n:ℝ)^(-100:ℤ) ∧
    (∀ S : Finset (Fin n), sam*S.card/2 ≤ dim (slotSpan L S)) ∧
    forcedMean L ∅ x ≤ a.error ∧
    ∀ R : Finset (Fin n), forcedMean L R x ≤ (x^R.card)⁻¹*a.error :=
  ⟨smallFixedLoss a L ⟨A.headNonneg,small.le⟩ first, smallWidth a small first,
    fixedAndForced a L raised⟩
