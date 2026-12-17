module
public import PermAllN.Wave93B.DoubleKernel

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Clifford
set_option maxHeartbeats 1600000

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

variable {D : Axes K V} {U : ℕ → Submodule K V} {j : ℕ}

def fill (n : ℕ) (U : ℕ → Submodule K V) (i : ℕ) := sz (U i) / C n i ^ 2
def incoming (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i+1 => f i

omit [FiniteDimensional K V] in
theorem fill_eq (hj : j ≤ n) : C n j ^ 2 * fill n U j = sz (U j) := by
  have e := c_pos hj
  rw [fill,mul_div_cancel₀ _ (by positivity)]

variable [Infinite K]

theorem floor_rank (h : Layers D U n) (hj : j<n) :
    ((n:ℚ)-j)^2 * sz (U j) ≤ (n:ℚ)^2 * peakK D (U j) := by
  classical
  obtain ⟨x,hx,he⟩ := select_op D.X {U j}
  obtain ⟨y,hy,hf⟩ := select_op D.Y {(U j).map x}
  have a := h.alongX j hj.le _ le_rfl x (he _ (by simp))
  have b := h.across j hj x hx y (hf _ (by simp))
  have ha : ((n:ℚ)-j)*sz (U j) ≤ n*im (U j) x := by
    nlinarith only [a,congrArg ((n:ℚ)*·) (null (U j) x)]
  have hb : ((n:ℚ)-j)*im (U j) x ≤ n*peakK D (U j) := by
    have hi := peak_ge hx hy (U j)
    rw [D.comm _ hx _ hy,im_mul] at hi
    have heq := null ((U j).map x) y
    unfold im at *
    linarith only [b,congrArg ((n:ℚ)*·) heq,
      mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℚ) n)]
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (show (j:ℚ)≤n by exact_mod_cast hj.le)),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℚ) n)]

theorem rank_lo (h : Layers D U n) (hj : j<n) :
    Jd n (j+1) * fill n U j ≤ peakK D (U j) := by
  have hn : 0<n := by omega
  have hc := c_pos hj.le
  have he : C n (j+1)*((j+1:ℕ):ℚ) = C n j * ((n:ℚ)-j) := by
    rw [stepC hj.le,Nat.cast_add,Nat.cast_one,div_mul_cancel₀ _ (by positivity)]
  rw [Jd,he,fill]
  field_simp
  linarith only [floor_rank h hj]

theorem rank_hi (h : Layers D U n) (hj : j<n) :
    peakK D (U j) ≤ Jd n (j+1) * fill n U (j+1) := by
  have hn : 0<n := by omega
  have hc := c_pos (show j+1 ≤ n from hj)
  have e : (n:ℚ)^2 * peakK D (U j) ≤ ((j+1:ℕ):ℚ)^2 * sz (U (j+1)) := by
    rcases (show j+1 ≤ n from hj).eq_or_lt with hh|hh
    · obtain ⟨x,hx,y,hy,he⟩ := peak_attained D (U j)
      rw [hh,← he]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← hh]
      exact sz_mono (h.extendsTo j hj x hx y hy)
    exact (two_bounds h hh).1
  rw [Jd,fill]
  field_simp
  linarith only [e]

theorem profile (h : Layers D U n) :
    Profile n (fill n U) (incoming (fun j => peakK D (U j))) := by
  constructor
  · intro i hi
    have hn : 0<n := by omega
    have hc := c_pos (show i+1 ≤ n from hi)
    exact le_of_mul_le_mul_left ((rank_lo h hi).trans (rank_hi h hi)) (by unfold Jd;positivity)
  · rintro (_|i) hi
    · simp [incoming,Jd]
    exact rank_hi h hi
  · intro i hi
    exact rank_lo h hi
  rintro (_|i) hi
  · simp [incoming]
  rw [fill_eq hi.le]
  exact (two_bounds h hi).2

end Clifford

end PermAllN.Wave93B
