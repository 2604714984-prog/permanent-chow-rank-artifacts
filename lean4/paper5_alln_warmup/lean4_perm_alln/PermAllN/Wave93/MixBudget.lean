module
public import PermAllN.Wave93.MixStep

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

theorem mix_add {p q u v m s j t : ℕ} (hp : 0 < p)
    (h : 2*n*(t*p) ≤ 2*n*u + j*s*p) (hg : n*u*q ≤ (n*m+s*q)*p)
    (hv : m+q^2=v) :
    2*n*((t+q)*q) ≤ 2*n*v + (j+2)*s*q := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = 2*n*(t*p)*q + 2*n*q^2*p := by ring
    _ ≤ (2*n*u + j*s*p)*q + 2*n*q^2*p :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
    _ = 2*(n*u*q) + j*s*p*q + 2*n*q^2*p := by ring
    _ ≤ 2*((n*m+s*q)*p) + j*s*p*q + 2*n*q^2*p :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hg) _) _
    _ = _ := by rw [← hv]; ring

theorem mix_close {k l s m D G u v A B : ℕ} (hn : 4 ≤ n) (hk : k+l=n)
    (hd : n ≤ D) (ha : A+B=G+D) (hs : s ≤ m)
    (hu : 2*n*(A*D) ≤ 2*n*u+k*s*D) (hv : 2*n*(B*D) ≤ 2*n*v+l*s*D)
    (hc : u+v ≤ (m-s)*D+2*s+D^2) : G ≤ m := by
  have hg : 4*s ≤ s*D := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (hn.trans hd)
  have e : m-s+s=m := Nat.sub_add_cancel hs
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*n*D from Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
  suffices hh : G*(2*n*D)+2*n*D^2 ≤ m*(2*n*D)+2*n*D^2 from Nat.le_of_add_le_add_right hh
  calc
    _ = 2*n*((A+B)*D) := by rw [ha]; ring
    _ = 2*n*(A*D)+2*n*(B*D) := by ring
    _ ≤ 2*n*u+k*s*D+(2*n*v+l*s*D) := Nat.add_le_add hu hv
    _ = 2*n*(u+v)+(k+l)*s*D := by ring
    _ ≤ 2*n*((m-s)*D+2*s+D^2)+(k+l)*s*D :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _
    _ = (m-s)*(2*n*D)+2*n*D^2+n*(4*s)+n*(s*D) := by rw [hk]; ring
    _ ≤ (m-s)*(2*n*D)+2*n*D^2+n*(s*D)+n*(s*D) :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hg) _) _
    _ = (m-s+s)*(2*n*D)+2*n*D^2 := by ring
    _ = _ := by rw [e]

variable [Fintype I] [LinearOrder I] [CharZero K] {L : I → Parent K n} {w : I → K}

theorem mix_arm (h : TrueTable w L) (P : Finset I) (hp : ∀ i ∈ P, Thin (L i))
    (hy : ∀ i ∉ P, n.choose 2 ≤ y (L i)) (e : ℕ) (he : 2*e ≤ n+2) :
    2*n*(arm n.choose e * n.choose e) ≤ 2*n*width L e + e*P.card*n.choose e := by
  induction e using Nat.twoStepInduction with
  | zero => rw [arm_zero,← pow_two,start_width h _ (by decide)]; omega
  | one => rw [arm_one,← pow_two,start_width h _ (by decide)]; omega
  | more j ih _ =>
    rw [arm_add]
    exact mix_add (Nat.choose_pos (by omega)) (ih (by omega))
      (mixed_step h P hp hy j (by omega)) (true_width h _)

theorem mixed_full_thin (hn : 2 ≤ n) (h : TrueTable w L) (hw : ∀ i, w i ≠ 0)
    (P : Finset I) (hp : ∀ i ∈ P, Thin (L i))
    (hy : ∀ i ∉ P, n.choose 2 ≤ y (L i)) : 2^(n-1) ≤ Fintype.card I := by
  by_cases he : n < 4
  · have e := bound_table hn h
    interval_cases n
    · rw [Dn_2] at e; exact e
    rw [Dn_3] at e; exact e
  let k := n/2
  let l := n-k
  have hk : k+l=n := by unfold l k; omega
  have hk₁ : 0 < k := by unfold k; omega
  have hk₂ : k < n := by unfold k; omega
  have hu := mix_arm h P hp hy k (by unfold k; omega)
  have hv := mix_arm h P hp hy l (by unfold l k; omega)
  rw [show n.choose l = n.choose k from Nat.choose_symm hk₂.le] at hv
  have hc := thin_pair h hw P hp hk
  rw [card_sdiff_of_subset (subset_univ P),card_univ] at hc
  exact mix_close (by omega : 4 ≤ n) hk (inner_choose hk₁ hk₂) (arm_pair (by omega) hk)
    (card_le_univ P) hu hv hc

end PermAllN.Wave93
