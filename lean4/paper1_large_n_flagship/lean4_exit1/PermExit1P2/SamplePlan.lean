module

public import PermExit1P2.SampleLimit

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

open Filter
open scoped Topology

theorem sampleUniform {x : ℝ} (hx : 0 < x) (hu : x < 1/2) :
    ∃ r : SampleRates, Tendsto (fun n => r.error n x) atTop (𝓝 0) ∧
    ∃ N : ℕ, ∀ n ≥ N, ∃ a : SampleScale n x, a.rates = r := by
  let d := (1/2-x)/32
  let r := sampleRates x d
  have hd : 0 < d := by unfold d;linarith
  have he : x+32*d=1/2 := by unfold d;ring
  have h := sampleBadLimit hx hd he
  have hy : 0 < log (r.y/x) := log_pos ((one_lt_div hx).mpr (by change x < x+d;linarith))
  have g : Tendsto (fun n => (1-r.bad n)*log (r.y/x)) atTop (𝓝 ((1-0)*log (r.y/x))) :=
    (tendsto_const_nhds.sub h).mul_const _
  refine ⟨r,?_,?_⟩
  · have lim := h.div g (by positivity)
    rw [zero_div] at lim
    exact lim
  apply eventually_atTop.mp
  have ps : 0 < sam := by unfold sam;positivity
  have nat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,windowEventually hd,sampleSandwich hx hd he,
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    nat.eventually (eventually_ge_atTop (1/sam)),
    nat.eventually (eventually_ge_atTop (2*18^2000))] with n hn win lower upper size big
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have pn : (0:ℝ)<n := lt_of_lt_of_le zero_lt_one hn'
  have bad : 0 < r.bad n ∧ r.bad n < 1 := ⟨lower.1,upper⟩
  refine ⟨⟨r,?_,⟨hn,?_⟩,⟨?_,samplePower hn' big⟩,bad,?_⟩,rfl⟩
  · simp only [r,sampleRates]
    exact ⟨hx,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · intro k hk
    obtain ⟨l,u⟩ := abs_le.mp (win k hk)
    have a : 7/16 ≤ (k:ℝ)/n := by linarith
    have b : (k:ℝ)/n ≤ 9/16 := by linarith
    refine ⟨a,b,?_,?_⟩
    · simp only [r,sampleRates,mul_div_assoc]
      linarith only [u,he,hd,mul_le_mul_of_nonneg_left a hd.le]
    · simp only [r,sampleRates]
      linarith only [u,he,hd,mul_le_mul_of_nonneg_left a hd.le]
  · apply (Nat.le_floor_iff (by positivity : 0 ≤ sam*n)).mpr
    rw [Nat.cast_one,mul_comm]
    exact (div_le_iff₀ ps).mp size
  · intro t
    have ha := pow_le_one₀ hx.le (show x ≤ 1 by linarith) (n:=t)
    have hb : 0 ≤ r.error n x := div_nonneg bad.1.le
      (mul_nonneg (sub_nonneg.mpr bad.2.le) hy.le)
    exact le_mul_of_one_le_left hb (one_le_inv₀ (by positivity) |>.mpr ha)

theorem uniformSampling {x : ℝ} (hx : 0 < x) (hu : x < 1/2) :
    ∃ r : SampleRates, Tendsto (fun n => r.error n x) atTop (𝓝 0) ∧
    ∃ N : ℕ, ∀ n ≥ N, ∃ a : SampleScale n x, a.rates = r ∧
      ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n) (I : P2BridgeInterface K n)
        (n2 : 2 ≤ n) (A : LocalInput I L n2), ColumnLaws I L →
      (Test2 L → SmallAll A) ∧
      (¬Test2 L → (n:ℝ)/10 < dim (slotSpan L univ) ∧ totalMean L ∅ (n/32) ≤ 210*log n) ∧
      (A.B < power n (-1) 8 →
        totalMean L ∅ ⌊sam*n⌋₊ ≤ A.B*(n:ℝ)^(-100:ℤ) ∧
        (∀ S : Finset (Fin n), sam*S.card/2 ≤ dim (slotSpan L S)) ∧
        forcedMean L ∅ x ≤ r.error n x ∧
        ∀ R : Finset (Fin n), forcedMean L R x ≤ (x^R.card)⁻¹*r.error n x) := by
  obtain ⟨r,h,N,g⟩ := sampleUniform hx hu
  refine ⟨r,h,N,fun m hm => ?_⟩
  obtain ⟨a,ha⟩ := g m hm
  refine ⟨a,ha,?_⟩
  rw [← ha]
  intro K _ _ L I n2 A laws
  exact part2_1 A a laws
