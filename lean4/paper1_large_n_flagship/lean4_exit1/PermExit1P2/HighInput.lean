module

public import PermExit1P2.OpenRoot
public import PermExit1P2.PaidPlan

@[expose] public section
noncomputable section
namespace Perm86.P2.Link
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Tall Initial Filter
open scoped Topology

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {p : NumericPlan src}

variable {η x : ℝ} {Y : Maximizer A η} {g : Grading I} {a : HighScale src n b c d}
    {Z : Space K n d} {t : ℕ} {r : History n}

def imageDensity (A : LocalInput I L n2) (V : Space K n A.s) (a : HighScale src n b c d)
    (Z : Space K n d) :=
  density (map₂ (I.mul _ _) (block I b a.constants.k Z A.X A.J) (layers A V b))

def deficit (A : LocalInput I L n2) (V : Space K n A.s) (a : HighScale src n b c d)
    (Z : Space K n d) :=
  density (layers A V b)-imageDensity A V a Z

theorem highUpper (h : Certificate g Y a Z t r H)
    (he : η ≤ (n:ℝ)^(-2:ℤ)) (hp : 0 ≤ η) :
    imageDensity A Y.Y a Z ≤ (1+a.constants.iter/n)*density (A.image Y.Y) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,w,_⟩ := h
  let q := stepsJ b d a.constants.k
  refine w.trans (mul_le_mul_of_nonneg_right (le_trans ?_ (a.room A.s A.valid.2).2.2)
    (by unfold density dim;positivity))
  have l : 0 ≤ layerRatio n A.s 2 := by unfold layerRatio;positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
    (add_le_add le_rfl he) (q-1)) (pow_nonneg l _)) (by unfold layerRatio;positivity)

theorem fineGap (h : Certificate g B.Y a Z t r H) :
    pot A B.Y.Y b c 0+density B.Y.Y-density (A.image B.Y.Y) ≤
      deficit A B.Y.Y a Z+shift L b c+2*a.constants.iter*(density B.Y.Y/n) := by
  have w := highUpper h le_rfl (by positivity)
  have z := Tall.strictDifference B
  have u : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have y : density B.Y.Y/(n:ℝ)^2 ≤ density B.Y.Y := by
    exact div_le_self B.tinyStart.1.le (one_le_pow₀ u)
  have m : 0 ≤ a.constants.iter/n := div_nonneg (a.room A.s A.valid.2).2.1.le (by positivity)
  have k := mul_le_mul_of_nonneg_left (show density (A.image B.Y.Y) ≤ 2*density B.Y.Y by linarith) m
  rw [Tall.atRoot]
  unfold deficit
  simp only [div_eq_mul_inv] at w k ⊢
  linarith only [w,k]

theorem coarseGap (Y : Maximizer A 0) (h : Certificate g Y a Z t r H) :
    pot A Y.Y b c 0+density Y.Y-density (A.image Y.Y) ≤
      deficit A Y.Y a Z+shift L b c+a.constants.iter/n := by
  have w := highUpper h (by positivity) le_rfl
  have y : density (A.image Y.Y) ≤ 1 :=
    (div_le_one (by exact_mod_cast Nat.choose_pos A.valid.1 :
      (0:ℝ) < n.choose (A.s+2))).mpr (layerCap _)
  have m : 0 ≤ a.constants.iter/n := div_nonneg (a.room A.s A.valid.2).2.1.le (by positivity)
  have k := mul_le_of_le_one_right m y
  rw [Tall.atRoot]
  unfold deficit
  linarith only [w,k]
