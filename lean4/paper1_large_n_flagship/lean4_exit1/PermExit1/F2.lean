module

public import PermExit1.MiddlePair

/-! Simultaneous readings, rank balances, symmetric-power width and full lifts. -/
@[expose] public section
noncomputable section
namespace PermExit1
open LinearMap Module
variable {K : Type*} [Field K] {n : ℕ}

theorem central_ratio (L : Parent K n) (hn : 2 ≤ n) (hw : width L (by omega) ≤ n/2) :
    (Htrue L (n/2) (by omega) : ℚ) / n.choose (n/2) ≤ 1/2 := by
  have hp : 0 < (n.choose (n/2) : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : n/2 ≤ n)
  rw [div_le_div_iff₀ hp (by norm_num), one_mul, mul_comm]
  exact_mod_cast (widthBoundH_central L hn hw).1

theorem shifted_ratio (L : Parent K n) (hn : 2 ≤ n) {r : ℕ} (he : n = 2*r) (hr : 2 ≤ r)
    (hw : width L (by omega) ≤ r) :
    (Htrue L (r-1) (by omega) : ℚ) / n.choose (r-1) ≤
      ((r+1 : ℕ) : ℚ) / ((2*(2*r-1) : ℕ) : ℚ) ∧
    ((r+1 : ℕ) : ℚ) / ((2*(2*r-1) : ℕ) : ℚ) ≤ 1/2 := by
  have hd : 0 < ((2*(2*r-1) : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2*(2*r-1))
  have hp : 0 < (n.choose (r-1) : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : r-1 ≤ n)
  obtain ⟨a,b,_⟩ := widthBoundH_shifted L hn he hr hw
  rw [div_le_div_iff₀ hp hd, div_le_div_iff₀ hd (by norm_num), one_mul, mul_comm _ (2 : ℚ),
    mul_comm _ (((2*(2*r-1) : ℕ) : ℚ))]
  exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩

variable {ι : Type*} {L : ι → Parent K n} {hn : 2 ≤ n}
  (A : EvalFamily L hn) (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n)

def incSpaces := (Vij A E i j hj, Nij A E i j hj)

theorem widthBoundH_reading :
    rk (singleRead A i j hj) ≤ Htrue (L i) j hj ∧
    Htrue (L i) j hj ≤ finrank K (Phi (L i) j hj) ∧
    finrank K (Phi (L i) j hj) ≤ (width (L i) (by omega) + j - 1).choose j :=
  ⟨widthRead _ _ _ (A.e i j), widthBoundH (L i) hn j hj⟩

theorem readings_tuple [CharZero K] (x : A.columns j) (t : E) :
    (realize (L t) j hj ((show ∀ s : E, Qi (L s) j hj from readings A E j hj x) t)).val =
    diff hj (A.e t j x) (term (L t)) := realize_read _ _ _ _

end PermExit1
