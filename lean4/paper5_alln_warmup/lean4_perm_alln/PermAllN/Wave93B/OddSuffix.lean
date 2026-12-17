module
public import PermAllN.Wave93B.Weights

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Clifford
set_option maxHeartbeats 1600000

variable {P r : ℕ → ℚ} {m l i : ℕ}

structure Profile (n : ℕ) (P r : ℕ → ℚ) : Prop where
  mono : ∀ j<n, P j ≤ P (j+1)
  upper : ∀ j≤n, r j ≤ Jd n j * P j
  lower : ∀ j<n, Jd n (j+1) * P j ≤ r (j+1)
  joint : ∀ j<n, (2*(n:ℚ)-j)*r j ≤ j*(C n j ^ 2 * P j - r (j+1))

def netW (n : ℕ) (P r : ℕ → ℚ) (j : ℕ) := C n j ^ 2 * P j - r j
def bill (n : ℕ) (P : ℕ → ℚ) (j : ℕ) := C n j * P j
def margin (n : ℕ) (P r : ℕ → ℚ) (m l : ℕ) :=
  seq (netW n P r) m + seq (netW n P r) l -
    C n m * (parity (bill n P) m + parity (bill n P) l)

theorem mirror (h : m+l=n) : C n l = C n m := by
  unfold C
  rw [show l=n-m by omega,Nat.choose_symm (by omega)]

theorem margin_one (hm : 1≤m) (hl : 1≤l) (h : m+l=n) :
    margin n (fun _ => 1) (Jd n) m l = reserveK n m := by
  have hw : netW n (fun _ => 1) (Jd n) = A n := by ext j;simp [netW,A]
  have hb : bill n (fun _ => 1) = C n := by ext j;simp [bill]
  rw [margin,hw,hb]
  exact base hm hl h

theorem rankFloor (hp : Profile n P r) (hi : i≤n) :
    A n i * P i ≤ netW n P r i := by
  rw [A,netW,sub_mul]
  exact sub_le_sub_left (hp.upper i hi) _

def oddTail (n m : ℕ) := C n m ^2 - 2*Jd n m - Jd n (m+1)

theorem odd_value (h : m+(m+1)=n) :
    m*oddTail n m = (2*(n:ℚ)-3*m)*Jd n m := by
  have hn : 0 < n := by omega
  unfold oddTail Jd
  rw [mirror h]
  subst n
  push_cast
  field_simp
  ring

theorem odd_end (hp : Profile n P r) (h : m+(m+1)=n) (hi : m=i+1)
    {z : ℚ} (hz : z ≤ P i) :
    oddTail n m * z ≤ C n m ^2 * P m - 2*r m - r (m+1) := by
  have hm : (0:ℚ)<m := by exact_mod_cast (show 0<m by omega)
  have hn : 0 ≤ 2*(n:ℚ)-3*m := by
    have he : 2*(n:ℚ) ≥ 3*m := by exact_mod_cast (show 2*n ≥ 3*m by omega)
    linarith
  have ge : Jd n m * z ≤ r m := by
    rw [hi]
    exact (mul_le_mul_of_nonneg_left hz (by unfold Jd;positivity)).trans (hp.lower _ (by omega))
  apply le_of_mul_le_mul_left _ hm
  rw [← mul_assoc,odd_value h]
  linarith only [mul_le_mul_of_nonneg_left ge hn,hp.joint m (by omega)]

theorem odd_split (P r : ℕ → ℚ) (h : m+(m+1)=n) :
    margin n P r m (m+1) =
      (∑ j ∈ Finset.range m, (2*netW n P r j - C n m * bill n P j)) +
      (C n m ^2 * P m - 2*r m - r (m+1)) := by
  rw [margin,parity_step,seq_add,seq_add]
  unfold seq
  rw [sum_range_succ _ m,sum_range_succ _ m,sum_sub_distrib,← mul_sum,← mul_sum]
  simp only [netW,bill,mirror h]
  ring

theorem odd_suffix (hp : Profile n P r) (hn : 2≤n) (h : m+(m+1)=n) :
    reserveK n m * P 0 ≤ margin n P r m (m+1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let m := i+1
  obtain ⟨z,hz,hz',he⟩ := cut_level P (w1 n) (C n m) i
    (fun j hj => hp.mono j (by omega)) (fun j hj => w1_step (by omega))
  have h1 := reserve_pos (m:=m) (by omega : 3≤n)
  apply (mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ reserveK n m)).trans
  rw [← margin_one (by omega) (by omega) h,odd_split _ _ h,odd_split _ _ h,add_mul,sum_mul]
  apply add_le_add
  · apply sum_le_sum
    intro j hj
    have hj' : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
    have e := mul_le_mul_of_nonneg_left (he j hj') (c_nn (n:=n) (i:=j))
    rw [← mul_assoc,← mul_assoc (C n j),mul_sub,w1_eq (by omega)] at e
    simp only [netW,bill,mul_one]
    have h2 := rankFloor hp (i:=j) (by omega)
    unfold A netW at h2
    unfold A m at e
    linarith
  rw [mul_one]
  exact odd_end hp h rfl hz'

end Clifford

end PermAllN.Wave93B
