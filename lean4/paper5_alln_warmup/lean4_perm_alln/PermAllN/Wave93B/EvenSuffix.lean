module
public import PermAllN.Wave93B.OddSuffix

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Clifford
set_option maxHeartbeats 1600000

variable {P r : ℕ → ℚ} {m i : ℕ}

def early (n : ℕ) (P r : ℕ → ℚ) (D : ℚ) (m : ℕ) :=
  2*((∑ j ∈ Finset.range m,netW n P r j) - D*(parity (bill n P) m - bill n P m))

theorem early_step (D : ℚ) :
    early n P r D (i+2) = early n P r D i +
      2*(netW n P r i + netW n P r (i+1) - D*bill n P i) := by
  unfold early
  rw [sum_range_succ,sum_range_succ _ i,parity_add]
  ring

theorem early_bound (hp : Profile n P r) (D z : ℚ) (hz : P 0 ≤ z)
    (hi : i ≤ n) (hn : 0<n)
    (hc : ∀ j, j+2 ≤ i → (w2 n j-D)*z ≤ (w2 n j-D)*P j) :
    early n (fun _ => 1) (Jd n) D i * z ≤ early n P r D i + 2*(z-P 0) := by
  induction i using Nat.twoStepInduction with
  | zero =>
    simp only [early,range_zero,sum_empty,show ∀ f, parity f 0 = f 0 from fun _ => rfl]
    linarith
  | one =>
    have h := hp.upper 0 (by omega)
    simp [early,show ∀ f, parity f 1 = f 1 from fun _ => rfl,netW,Jd,C] at h ⊢
    linarith
  | more i ih _ =>
    rw [early_step,early_step,add_mul,add_right_comm _ _ (2*(z-P 0))]
    apply add_le_add (ih (by omega) (fun j hj => hc j (by omega)))
    have h := mul_le_mul_of_nonneg_left (hc i le_rfl) (c_nn (n:=n) (i:=i))
    rw [← mul_assoc,← mul_assoc (C n i),mul_sub,w2_eq hn (by omega)] at h
    have h2 := (mul_le_mul_of_nonneg_left (hp.mono i (by omega))
      (A_nn (n:=n) (i:=i+1) (by omega))).trans (rankFloor hp (by omega))
    have h1 := rankFloor hp (i:=i) (by omega)
    unfold A at h h1 h2
    simp only [netW,bill,mul_one] at *
    linarith only [h,h1,h2]

def finishE (n : ℕ) (P r : ℕ → ℚ) (m : ℕ) :=
  C n (m+1) ^ 2 * P (m+1) - r (m+1) - r (m+2) - 2*r m

theorem even_split (P r : ℕ → ℚ) (h : m+(m+2)=n) :
    margin n P r m (m+2) = early n P r (C n m) m + finishE n P r m := by
  rw [margin,seq_add,seq_add,parity_add]
  unfold seq early finishE
  rw [sum_range_succ _ m]
  simp only [netW,bill,mirror h]
  ring

theorem even_value (h : m+(m+2)=n) :
    finishE n (fun _ => 1) (Jd n) m = 2*(Jd n (m+1)-Jd n m) := by
  unfold finishE Jd
  rw [mirror h,stepC (by omega)]
  subst n
  push_cast
  field_simp
  ring

theorem even_end (hp : Profile n P r) (h : m+(m+2)=n) {z : ℚ} (hz : z ≤ P m) :
    finishE n (fun _ => 1) (Jd n) m * z ≤ finishE n P r m := by
  have hnn : 0<n := by omega
  have hi : Jd n m ≤ Jd n (m+1) := by
    unfold Jd
    have hm : C n (m+1) * ((m+1:ℕ):ℚ) = C n m * ((n:ℚ)-m) := by
      rw [stepC (by omega),Nat.cast_add,Nat.cast_one,div_mul_cancel₀ _ (by positivity)]
    rw [hm]
    have hc := c_nn (n:=n) (i:=m)
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hx : (n:ℚ) = m+(m+2:ℚ) := by exact_mod_cast h.symm
    exact mul_le_mul_of_nonneg_left (by linarith) hc
  have he : 3*r (m+1) ≤ C n (m+1)^2 * P (m+1) - r (m+2) := by
    have e := hp.joint (m+1) (by omega)
    have eq : 2*(n:ℚ)-((m+1:ℕ):ℚ) = ((m+1:ℕ):ℚ)*3 := by
      subst n;push_cast;ring
    rw [eq,mul_assoc] at e
    exact le_of_mul_le_mul_left e (by positivity)
  rw [even_value h]
  apply (mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ 2*(Jd n (m+1)-Jd n m))).trans
  unfold finishE
  linarith only [he,hp.lower m (by omega),hp.upper m (by omega)]

theorem even_suffix (hp : Profile n P r) (h : m+(m+2)=n) :
    reserveK n m * P 0 ≤ margin n P r m (m+2) := by
  have h1 : 2 ≤ reserveK n m ∧ margin n (fun _ => 1) (Jd n) m (m+2)=reserveK n m := by
    by_cases hm : m=0
    · subst m n
      norm_num [reserveK,Nat.centralBinom_eq_two_mul_choose,margin,seq,parity_add,
        show ∀ f, parity f 0=f 0 from fun _ => rfl,bill,netW,C,Jd,Finset.sum_range_succ,Nat.choose]
    exact ⟨reserve_pos (by omega),margin_one (by omega) (by omega) h⟩
  obtain ⟨z,hz,hz',he⟩ := cut_level P (w2 n) (C n m) (m-2)
    (fun j hj => hp.mono j (by omega)) (fun j hj => w2_step (by omega))
  have hm := hz'.trans (sorted (w:=P) (m:=n) hp.mono (Nat.sub_le m 2) (by omega))
  have e := early_bound hp (C n m) z hz (i:=m) (by omega) (by omega) (fun j hj => he j (by omega))
  have e' := even_end hp h hm
  have a := congrArg (· * z) h1.2
  rw [even_split _ _ h,add_mul] at a
  rw [even_split _ _ h]
  linarith only [a,e,e',mul_nonneg (sub_nonneg.mpr h1.1) (sub_nonneg.mpr hz)]

theorem suffix_nonnegative (hp : Profile n P r) (hn : 2≤n) {l : ℕ}
    (h : m+l=n) (ha : l=m+1 ∨ l=m+2) : reserveK n m * P 0 ≤ margin n P r m l := by
  rcases ha with rfl|rfl
  · exact odd_suffix hp hn h
  exact even_suffix hp h

end Clifford

end PermAllN.Wave93B
