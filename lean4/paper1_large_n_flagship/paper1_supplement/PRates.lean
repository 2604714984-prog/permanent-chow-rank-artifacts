import PermExit1P2.GBoardPhysical
import PermExit1P2.SampleTail

/-! Fixed rates below one half, lemma `lem:fixed-rates-below-one-half`.
The finite encounter inequality applies to every sample of size at most
the complement of the tested layer. A second, slightly smaller Bernoulli
rate turns a probability estimate into a bound on the mean nullity. -/

noncomputable section
namespace Paper1
open Perm86.P2 Finset Filter Real
open scoped Topology

universe u
variable {K : Type u} [Field K] {n k : ℕ} {x y d b : ℝ}

/-- The slot loss for actual products. The bridge extends the layer by zero
for invalid indices, allowing sequences defined at every natural number. -/
def slotLoss [CharZero K] (L : Parent K n) (k : ℕ) : ℝ :=
  1 - density ((Ground.bridge K n).phi L k)

theorem slotLoss_eq [CharZero K] (L : Parent K n) (hk : k ≤ n) :
    slotLoss L k = 1 - density (PermExit1.Phi L k hk) := by
  simp [slotLoss, Ground.bridge, hk]

/-- A fixed-size sample fits in the complementary layer. Binomial
concentration then suffices to pass to independent sampling. -/
theorem fixedRateEncounter [CharZero K] (L : Parent K n) (hn : 2 ≤ n)
    (hy : 0 < y) (hu : y < 1) (hd : 0 < d)
    (lo : 1/4 ≤ (k:ℝ)/n) (hi : (k:ℝ)/n ≤ 1 - (y+d)) :
    bernOver univ y (dependentEvent L) ≤ 4 * slotLoss L k + (d^2)⁻¹ * (n:ℝ)⁻¹ := by
  let r := ⌊(y+d)*n⌋₊
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr : (r:ℝ) ≤ (y+d)*n := Nat.floor_le (by positivity)
  have hkr : k+r ≤ n := by
    have h : (k:ℝ) + r ≤ n := by linarith [(div_le_iff₀ pn).mp hi]
    exact_mod_cast h
  have h₀ : nullity L ∅ = 0 := by
    unfold nullity slotSpan
    rw [coe_empty, Set.image_empty, Submodule.span_empty]
    simp [dim]
  have g := fixedEncounter n univ ∅ k r (by simp) hkr h₀
    ((Ground.columns L hn).system k (by omega))
  simp only [empty_union] at g
  change (k:ℝ)/n * fixedMean univ (dependentEvent L) r ≤ slotLoss L k at g
  have nn : 0 ≤ fixedMean univ (dependentEvent L) r :=
    div_nonneg (sum_nonneg fun T _ => (depRange L T).1) (by positivity)
  exact (depBernUpper L (show r ≤ n by omega) hy.le hu.le).trans
    (add_le_add (by linarith only [g, mul_le_mul_of_nonneg_right lo nn])
      (binGap hy hu hd le_rfl (by omega)))

/-- A low probability of positive nullity at rate y bounds the entire
mean at rate x. This also covers the case where dependence is impossible. -/
theorem fixedRateMean (L : Parent K n) (hx : 0 < x) (hxy : x < y)
    (hy : y < 1) (hb : b < 1)
    (encounter : bernOver univ y (dependentEvent L) ≤ b) :
    forcedMean L ∅ x ≤ -log (1-b) / log (y/x) := by
  let t := log (y/x)
  have hp := hx.trans hxy
  have ht : 0 < t := log_pos ((one_lt_div hx).mpr hxy)
  have rate : x ≤ y * exp (-t) := by
    unfold t
    rw [exp_neg, exp_log (by positivity)]
    exact le_of_eq (by field_simp)
  have g := smallerRate univ (nullity L) ⟨hp.le, hy.le⟩
    ⟨hx.le, hxy.le.trans hy.le⟩ ht.le rate (nullityJump L)
  have h : 1 ≤ bernOver univ y (dependentEvent L) +
      bernOver univ y (fun T => exp (-t * nullity L T)) := by
    rw [← bernAdd]
    apply (bernConst univ y 1).ge.trans (bernMono _ hp.le hy.le ?_)
    intro T _
    unfold dependentEvent
    split
    · exact le_add_of_nonneg_right (exp_pos _).le
    · next hn =>
      rw [le_antisymm (le_of_not_gt hn) (nullityNonneg _ _), mul_zero, exp_zero, zero_add]
  have e : 1-b ≤ exp (-t * bernOver univ x (nullity L)) := by
    linarith only [h, g, encounter]
  have hc := log_le_log (sub_pos.mpr hb) e
  rw [log_exp] at hc
  have he : forcedMean L ∅ x = bernOver univ x (nullity L) := by
    simp [forcedMean, bernWeight, bernOver]
  rw [he, le_div_iff₀ ht]
  linarith only [hc]

/-- The cost for a union with Q is paid at the actual Bernoulli rate x. -/
theorem fixedRateForced (L : Parent K n) (hx : 0 < x) (hu : x ≤ 1)
    {M : ℕ} (Q : Finset (Fin n)) (hQ : Q.card ≤ M) :
    0 ≤ forcedMean L Q x ∧ forcedMean L Q x ≤ (x^M)⁻¹ * forcedMean L ∅ x := by
  have nn : ∀ R : Finset (Fin n), 0 ≤ forcedMean L R x := by
    intro R
    rw [bernForced]
    exact bernPositive _ hx.le hu (fun T => nullityNonneg _ _)
  exact ⟨nn Q, (forceCost L Q hx hu).trans (mul_le_mul_of_nonneg_right
    (inv_anti₀ (by positivity) (pow_le_pow_of_le_one hx.le hu hQ)) (nn ∅))⟩

/-- One vanishing bound works simultaneously over every field, parent,
admissible layer and forced set with the prescribed cardinality cap.
Any vanishing upper envelope for the slot loss is allowed. -/
theorem fixedRatesUniform (hx : 0 < x) (hu : x < 1/2) (M : ℕ)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n)
        (k : ℕ), |(k:ℝ)/n - 1/2| ≤ (1/2-x)/3 → slotLoss L k ≤ δ n →
        ∀ Q : Finset (Fin n), Q.card ≤ M → 0 ≤ forcedMean L Q x ∧ forcedMean L Q x ≤ E n := by
  let d := (1/2-x)/3
  let y := x+d
  let b := fun n : ℕ => 4 * δ n + (d^2)⁻¹ * (n:ℝ)⁻¹
  have hd : 0 < d := by unfold d; linarith
  have he : x+3*d = 1/2 := by unfold d; ring
  have hxy : x < y := by unfold y; linarith
  have hy : y < 1 := by unfold y; linarith
  have invlim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, mul_zero, add_zero] using
      (hδ.const_mul 4).add (invlim.const_mul ((d^2)⁻¹))
  refine ⟨fun n => (x^M)⁻¹ * (-log (1-b n) / log (y/x)), ?_, ?_⟩
  · have ht : Tendsto (fun n => 1-b n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hb
    simpa using (((ht.log one_ne_zero).neg.div_const (log (y/x))).const_mul ((x^M)⁻¹))
  filter_upwards [eventually_ge_atTop 2, hb.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hbn K _ _ L k hk hδk Q hQ
  obtain ⟨lo,hi⟩ := abs_le.mp hk
  have enc : bernOver univ y (dependentEvent L) ≤ b n := by
    refine (fixedRateEncounter L hn (hx.trans hxy) hy hd (k := k) ?_ ?_).trans
      (add_le_add (mul_le_mul_of_nonneg_left hδk (by norm_num)) le_rfl)
    · linarith
    · unfold y d
      linarith
  obtain ⟨nn,cost⟩ := fixedRateForced L hx (hxy.trans hy).le Q hQ
  exact ⟨nn, cost.trans (mul_le_mul_of_nonneg_left
    (fixedRateMean L hx hxy hy hbn enc) (by positivity))⟩

/-- Both limits in the paper, with the field, product, layer and bounded
set all allowed to vary with n. No band entrance hypothesis is needed. -/
theorem fixedRatesBelowOneHalf (hx : 0 < x) (hu : x < 1/2)
    {K : ℕ → Type u} [∀ n, Field (K n)] [∀ n, CharZero (K n)]
    (L : ∀ n, Parent (K n) n) (k : ℕ → ℕ)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 (1/2)))
    (hδ : Tendsto (fun n => slotLoss (L n) (k n)) atTop (𝓝 0)) :
    Tendsto (fun n => forcedMean (L n) ∅ x) atTop (𝓝 0) ∧
    ∀ (M : ℕ) (Q : ∀ n, Finset (Fin n)), (∀ᶠ n in atTop, (Q n).card ≤ M) →
      Tendsto (fun n => forcedMean (L n) (Q n) x) atTop (𝓝 0) := by
  suffices h : ∀ (M : ℕ) (Q : ∀ n, Finset (Fin n)), (∀ᶠ n in atTop, (Q n).card ≤ M) →
      Tendsto (fun n => forcedMean (L n) (Q n) x) atTop (𝓝 0) from
    ⟨h 0 (fun _ => ∅) (Eventually.of_forall fun _ => by simp), h⟩
  intro M Q hQ
  obtain ⟨E,hE,all⟩ := fixedRatesUniform.{u} hx hu M hδ
  have near := (Metric.tendsto_nhds.mp hk) ((1/2-x)/3) (by linarith)
  have ev : ∀ᶠ n in atTop, 0 ≤ forcedMean (L n) (Q n) x ∧
      forcedMean (L n) (Q n) x ≤ E n := by
    filter_upwards [all,near,hQ] with n hn ha hb
    rw [Real.dist_eq] at ha
    exact hn (K n) (L n) (k n) ha.le le_rfl (Q n) hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE
    (ev.mono fun _ h => h.1) (ev.mono fun _ h => h.2)

end Paper1
