module

public import PermExit1P2.Comparison

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n s : ℕ}

def layerWords (n s : ℕ) :
    Word n s ≃ {T : Finset (Fin n) // T ∈ (univ : Finset (Fin n)).powersetCard s} where
  toFun w := ⟨w.val,mem_powersetCard.mpr ⟨subset_univ _,w.property⟩⟩
  invFun w := ⟨w.val,(mem_powersetCard.mp w.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem layerCap (V : Space K n s) : dim V ≤ n.choose s := by
  have a := finrank_le V
  unfold Layer at a
  rw [Module.finrank_pi,Fintype.card_congr (layerWords n s), Fintype.card_coe,card_powersetCard,
    card_univ,Fintype.card_fin] at a
  unfold dim
  exact_mod_cast a

variable [CharZero K] {L : Parent K n} {n2 : 2 ≤ n} {I : P2BridgeInterface K n}
    {src : P2NumericInterface} {p : NumericPlan src}

theorem LocalInput.headCap (A : LocalInput I L n2) : A.B ≤ 2 := by
  unfold LocalInput.B
  apply le_trans (b:=∑ _a : Fin 2, (1:ℝ))
  · refine sum_le_sum fun i _ => ?_
    let O := I.outer L (A.heads i) (A.head_le i)
    have hc : (0:ℝ) < n.choose (A.heads i) := by exact_mod_cast Nat.choose_pos (A.head_le i)
    apply (div_le_one (by positivity)).mpr
    linarith only [layerCap O,layerCap (I.phi L (A.heads i) ⊓ O)]
  · simp

theorem largeHeadFactor {P : ℝ} (hn : 2 ≤ n) (hP : power n (-1) 8 /2 ≤ P) :
    5 ≤ (36*(n:ℝ)^2+11)*P := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn' : (0:ℝ) < n := by linarith
  have g : (n:ℝ)⁻¹ ≤ power n (-1) 8 := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)
  have he : 1 ≤ n*P*2 := by
    have e : (n:ℝ)⁻¹ ≤ 2*P := by linarith
    have a := mul_le_mul_of_nonneg_left e hn'.le
    rw [mul_inv_cancel₀ hn'.ne'] at a
    linarith
  have hp : 0 ≤ P := le_trans (by positivity : 0 ≤ (n:ℝ)⁻¹/2) (by linarith)
  linarith only [hp,he,mul_le_mul_of_nonneg_right h (mul_nonneg hn'.le hp)]

theorem allSmallFactor (hn : 2 ≤ n) :
    1/2 ≤ 1-(n:ℝ)^(-12:ℤ)-2*(n:ℝ)^(-11:ℤ) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have a : (n:ℝ)^(-12:ℤ) ≤ 2^(-12:ℤ) :=
    by
      rw [zpow_neg,zpow_neg,zpow_ofNat,zpow_ofNat]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h _)
  have d : (n:ℝ)^(-11:ℤ) ≤ 2^(-11:ℤ) :=
    by
      rw [zpow_neg,zpow_neg,zpow_ofNat,zpow_ofNat]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h _)
  norm_num at a d ⊢
  linarith

/-- 两个入口共享粗支常数。大首给下游的系数，小首保留完整的逐箭费用。 -/
theorem headCosts (a : LocalNumeric p n) (A : LocalInput I L n2) :
    (arrowCount A:ℝ)*A.B/(n:ℝ)^2 ≤ A.B/2 ∧
    (power n (-1) 8 ≤ A.B →
      (arrowCount A:ℝ)*a.coarse.caps.big*log n/n ≤ A.B/2 ∧
      ∀ P M F : ℝ, A.B-(arrowCount A:ℝ)*a.coarse.caps.big*log n/n ≤ P →
        M ≤ 1/2 → F ≤ 2 → A.B+M+F ≤ (36*(n:ℝ)^2+11)*P) := by
  obtain ⟨c,d⟩ := arrowCountBound A
  have h : (2:ℝ) ≤ n := by exact_mod_cast n2
  refine ⟨smallAbsorb h A.headNonneg (by exact_mod_cast c),fun big => ?_⟩
  have g := coarseAbsorb a big d
  refine ⟨g,fun P M F hP hM hF => ?_⟩
  apply le_trans _ (largeHeadFactor n2 (by linarith : power n (-1) 8/2 ≤ P))
  linarith [A.headCap]
