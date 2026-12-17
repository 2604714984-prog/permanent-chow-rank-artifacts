module
public import PermAllN.Wave93B.TensorBound

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

open scoped FinsetFamily

def Supports (n k t p q x : ℕ) : Bool :=
  (List.range (n.choose k + 1)).all (fun i =>
    decide ((cascade n k t x)^q * i^p ≤ (cascade n k t i)^q * x^p))

theorem one_axis {k t p q x : ℕ} (ht : t ≤ k) (hp : 0 < p) (hx : 0 < x)
    (he : Supports n k t p q x) (A : Finset (Face n)) (ha : ∀ S ∈ A, S.card = k) :
    (cascade n k t x : ℝ)^((q : ℝ)/p) / x * A.card ≤ ((∂^[k-t] A).card : ℝ)^((q : ℝ)/p) := by
  have hm : A.card ≤ n.choose k := by
    rw [← levels_card]
    exact card_le_card fun _ h => mem_powersetCard.mpr ⟨subset_univ _,ha _ h⟩
  have h := of_decide_eq_true (List.all_eq_true.mp he A.card (List.mem_range.mpr (by omega)))
  have e := h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (cascade_bound le_rfl ht A ha hm) q))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
  have r (a : ℕ) : ((a : ℝ)^((q : ℝ)/p))^p = (a : ℝ)^q := by
    rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
  rw [mul_pow,mul_pow,r,r]
  exact_mod_cast e

theorem board_cut {k t p q x R s : ℕ} (ht : t ≤ k) (hp : 0 < p) (hq : p ≤ q) (hx : 0 < x)
    (he : Supports n k t p q x)
    (hb : s^q * (x^2)^p < (cascade n k t x ^ 2)^q * R^p)
    {F : Finset (Box n)} (hf : ∀ u ∈ F, u.1.card = k ∧ u.2.card = k) (hr : R ≤ F.card) :
    s+1 ≤ (SubBoards F t).card := by
  let d := cascade n k t x
  let z := (q : ℝ)/p
  have hz : 1 ≤ z := (one_le_div (by positivity)).mpr (by exact_mod_cast hq)
  have e := power_two_axis ht F hf hz (by positivity) (one_axis ht hp hx he)
  change ((d : ℝ)^z / x)^2 * (F.card : ℝ) ≤ ((SubBoards F t).card : ℝ)^z at e
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at e
  have g := pow_le_pow_left₀ (by positivity) e p
  have r (a : ℕ) : ((a : ℝ)^z)^p = (a : ℝ)^q := by
    rw [← Real.rpow_mul_natCast (by positivity),show z * p = (q : ℝ) from div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
  rw [mul_pow,mul_pow,pow_right_comm ((d : ℝ)^z),r,r,← pow_mul, mul_comm q, pow_mul] at g
  have hu : (d^2)^q * F.card^p ≤ (SubBoards F t).card^q * (x^2)^p := by exact_mod_cast g
  by_contra! h
  exact hb.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr p)).trans (hu.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show (SubBoards F t).card ≤ s by omega) q))))

end PermAllN.Wave93B

