module

public import PermExit1P2.SampleTail

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

open Filter
open scoped Topology
variable {x d : ℝ}

theorem windowEventually (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ k, window n k → |(k:ℝ)/n-1/2| ≤ d := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (14/d)),eventually_ge_atTop 1] with n hn h₀ k hk
  have p : (1:ℝ) ≤ n := by exact_mod_cast h₀
  have a : (0:ℝ)<n := by linarith only [p]
  have b : 1 ≤ power n 3 4 := Real.one_le_rpow p (by norm_num)
  have u : (n:ℝ)^(1/4:ℝ)*power n 3 4 = n := by
    rw [power,← Real.rpow_add a]
    norm_num
  have g := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hn) (by linarith : 0 ≤ power n 3 4)
  rw [mul_right_comm _ d,u] at g
  obtain ⟨l,r⟩ := abs_le.mp hk
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ a,sub_le_iff_le_add,div_le_iff₀ a]
  constructor <;> linarith

theorem samplePower (hn : (1:ℝ) ≤ n) (large : 2*(18:ℝ)^2000 ≤ n)
    (B : ℝ) (hB : B ∈ Set.Icc 0 (power n (-1) 8)) :
    2*n*(18*B)^2000 ≤ B*(n:ℝ)^(-100:ℤ) := by
  have p : (0:ℝ)<n := by linarith only [hn]
  have b := hB.1
  have h : (n:ℝ)^2 * (power n (-1) 8)^1999 ≤ (n:ℝ)^(-100:ℤ) := by
    rw [power,← Real.rpow_mul_natCast p.le,← Real.rpow_two,← Real.rpow_add p,← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  rw [mul_pow,show B^2000=B^1999*B from pow_succ B 1999]
  have a := mul_le_mul_of_nonneg_right large p.le
  rw [← sq] at a
  calc
    _ = B*((2*18^2000*n)*B^1999) := by
      rw [← mul_assoc,← mul_assoc,mul_comm B,mul_right_comm (2:ℝ)]
    _ ≤ B*((n:ℝ)^2*(power n (-1) 8)^1999) := mul_le_mul_of_nonneg_left
      (mul_le_mul a (pow_le_pow_left₀ b hB.2 _) (pow_nonneg b _) (sq_nonneg _)) b
    _ ≤ _ := mul_le_mul_of_nonneg_left h b

theorem sampleSandwich (hx : 0 < x) (hd : 0 < d) (he : x+32*d=1/2) :
    ∀ᶠ n : ℕ in atTop, 0 < (sampleRates x d).bad n ∧
      (sampleRates x d).bad n ≤ 8*power n (-1) 8+tailEnvelope n d := by
  filter_upwards [windowEventually hd,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (1/d))]
    with n win hn large
  have hp : 0 < power n (-1) 8 := by unfold power;positivity
  let r := sampleRates x d
  let f := fun k => sampleFailure n k r.y r.q r.ε
  let D := {v : ℝ | ∃ k, window n k ∧ v = f k}
  have ub : ∀ v ∈ D, v ≤ tailEnvelope n d := by
    rintro _ ⟨k,hk,rfl⟩
    exact sampleTailBound hx hd he hn (by rw [mul_comm];exact (div_le_iff₀ hd).mp large) k (win k hk)
  have a : window n (n/2) := by
    have h₁ : 2*(↑(n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    have h₂ : (n:ℝ) ≤ 2*↑(n/2:ℕ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    have p : 0 ≤ power n 3 4 := by unfold power;positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have mem : f (n/2) ∈ D := ⟨_,a,rfl⟩
  have lower : 0 ≤ f (n/2) := by
    have h : 0 < r.y := by unfold r sampleRates;dsimp;positivity
    have h' : 0 ≤ 1-r.y := by change 0 ≤ 1-(x+d);linarith
    unfold f sampleFailure
    dsimp only
    apply add_nonneg
    · apply add_nonneg
      · apply sum_nonneg
        intro _ _
        apply urnPositive
        intro _
        split <;> norm_num
      · apply urnPositive
        intro _
        split <;> norm_num
    · apply sum_nonneg
      intro _ _
      split <;> positivity
  exact ⟨add_pos_of_pos_of_nonneg (by positivity : 0 < 8*power n (-1) 8)
      (lower.trans (le_csSup ⟨_,ub⟩ mem)),add_le_add le_rfl (csSup_le ⟨_,mem⟩ ub)⟩

theorem sampleBadLimit (hx : 0 < x) (hd : 0 < d) (he : x+32*d=1/2) :
    Tendsto (sampleRates x d).bad atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => power n (-1) 8) atTop (𝓝 0) := by
    simpa only [power,neg_div,Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have b : Tendsto (fun n : ℕ => (n:ℝ)*exp (-(d^2)*n)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (d^2) (by positivity)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have c : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have e := sampleSandwich hx hd he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _
    (e.mono fun _ h => h.1.le) (e.mono fun _ h => h.2)
  simpa only [mul_zero,add_zero,tailEnvelope] using
    (a.const_mul 8).add ((b.const_mul 6).add (c.const_mul ((d^2)⁻¹)))
