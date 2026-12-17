module
public import PermAllN.Wave93B.Centre

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Clifford
set_option maxHeartbeats 1600000

variable {i j m : ℕ}

theorem c_nn : 0 ≤ C n i := by unfold C;positivity
theorem c_pos (h : i ≤ n) : 0 < C n i := by unfold C;exact_mod_cast Nat.choose_pos h
theorem stepC (h : i ≤ n) :
    C n (i+1) = C n i * ((n:ℚ)-i)/(i+1) := by
  apply (eq_div_iff (by positivity)).mpr
  have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq n i)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h,Nat.cast_add,Nat.cast_one] at e
  exact e

theorem A_nn (hi : i ≤ n) : 0 ≤ A n i := by
  have h : C n i * i / n ≤ C n i := by
    by_cases he : n=0
    · simpa [he] using (c_nn (n:=n) (i:=i))
    exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) c_nn)
  exact sub_nonneg.mpr (pow_le_pow_left₀ (by have := c_nn (n:=n) (i:=i);positivity) h 2)

def w1 (n i : ℕ) := 2 * C n i * ((n:ℚ)^2-i^2) / n^2
def w2 (n i : ℕ) := C n i *
  (((n:ℚ)-i)^2/(i+1)^2 + 2*i*((n:ℚ)-i)/n^2)

theorem w1_eq (hn : 0<n) : C n i * w1 n i = 2*A n i := by
  unfold w1 A Jd
  field_simp

theorem w2_eq (hn : 0<n) (hi : i≤n) : C n i * w2 n i = A n i + A n (i+1) := by
  unfold w2 A Jd
  rw [stepC hi]
  push_cast
  field_simp
  ring

theorem w1_step (h : 2*i+3 ≤ n) : w1 n i ≤ w1 n (i+1) := by
  have hn : 0<n := by omega
  unfold w1
  rw [stepC (by omega)]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc := c_pos (n:=n) (i:=i) (by omega)
  field_simp
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd]
  push_cast
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem w2_step (h : 2*i+6 ≤ n) : w2 n i ≤ w2 n (i+1) := by
  have hn : 0<n := by omega
  unfold w2
  rw [stepC (by omega),mul_add,mul_add]
  push_cast
  have hc := c_pos (n:=n) (i:=i) (by omega)
  have hh : 0 < (n:ℚ)-i := sub_pos.mpr (by exact_mod_cast (show i<n by omega))
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  apply add_le_add
  · field_simp
    rw [hd]
    push_cast
    ring_nf
    nlinarith
  field_simp
  rw [hd]
  push_cast
  nlinarith

theorem sorted {w : ℕ → ℚ} (hw : ∀ a<m, w a ≤ w (a+1)) (hi : i≤j) (hj : j≤m) :
    w i ≤ w j := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hw _ (by omega))

theorem cut_level (P w : ℕ → ℚ) (D : ℚ) (m : ℕ)
    (hp : ∀ a<m, P a ≤ P (a+1)) (hw : ∀ a<m, w a ≤ w (a+1)) :
    ∃ z, P 0 ≤ z ∧ z ≤ P m ∧ ∀ i≤m, (w i-D)*z ≤ (w i-D)*P i := by
  let F := insert 0 ((Finset.range (m+1)).filter (fun i => w i < D))
  have hn : F.Nonempty := ⟨0,mem_insert_self ..⟩
  let k := F.max' hn
  have hk : k ∈ F := max'_mem F hn
  have hm : k ≤ m := by simp only [F,mem_insert,mem_filter,mem_range] at hk;omega
  refine ⟨P k,sorted hp (by omega) hm,sorted hp hm le_rfl,?_⟩
  intro i hi
  rcases lt_trichotomy i k with he|rfl|he
  · have hk' : w k < D := (mem_filter.mp ((mem_insert.mp hk).resolve_left (by omega))).2
    exact mul_le_mul_of_nonpos_left (sorted hp he.le hm)
      (sub_nonpos.mpr ((sorted hw he.le hm).trans hk'.le))
  · exact le_rfl
  have hw' : D ≤ w i := by
    by_contra! h
    have hh : i ∈ F := mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
    exact he.not_ge (le_max' F i hh)
  exact mul_le_mul_of_nonneg_left (sorted hp he.le hi) (sub_nonneg.mpr hw')

end Clifford

end PermAllN.Wave93B
