module
public import PermAllN.Wave93B.Potential

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Ferrers
open scoped FinsetFamily

theorem use_test {i x r : ℕ} (hx : 0 < x) (hr : x ≤ r) (hi : i*x + r ≤ 126) :
    bound i x r ≤ bound i (x-1) r ∧ bound i x r ≤ cost i x + bound (i+1) x (r-x) := by
  have h := Nat.mul_le_mul_left i hx
  have e : (i+1)*x ≤ 126 := by rw [Nat.add_mul,one_mul];omega
  have ha : x-1 < 126/(i+1) := by
    have he := (Nat.le_div_iff_mul_le (by omega : 0 < i+1)).mpr (show x*(i+1) ≤ 126 by rwa [mul_comm])
    omega
  have hb : r-x < 127-(i+1)*x := by rw [Nat.add_mul,one_mul];omega
  have ht := List.all_eq_true.mp tested i (List.mem_range.mpr (by omega))
  have hk := List.all_eq_true.mp ht (x-1) (List.mem_range.mpr ha)
  rw [Nat.sub_add_cancel hx] at hk
  have h' := List.all_eq_true.mp hk (r-x) (List.mem_range.mpr hb)
  rw [Nat.add_sub_of_le hr] at h'
  exact of_decide_eq_true h'

theorem put_row {i m x r : ℕ} (hx : 0 < x) (hm : x ≤ m) (hr : x ≤ r) (hi : i*m+r ≤ 126) :
    bound i m r ≤ cost i x + bound (i+1) x (r-x) := by
  induction m,hm using Nat.le_induction with
  | base => exact (use_test hx hr hi).2
  | succ m h ih =>
    have hp := ih (by rw [Nat.mul_succ] at hi;omega)
    by_cases ha : m+1 ≤ r
    · exact (use_test (Nat.succ_pos _) ha hi).1.trans hp
    simpa only [bound,min_eq_right (show r ≤ m by omega),min_eq_right (show r ≤ m+1 by omega),
      ite_eq_right (show m ≠ 0 by omega), ite_eq_right (show m+1 ≠ 0 by omega)] using hp

def chosen (t : ℕ) := t=2 ∨ t=4 ∨ t=6 ∨ t=0

theorem dstep {t : ℕ} (ht : chosen t) {x : ℕ} (hx : x < 126) : D t x ≤ D t (x+1) := by
  have e : (List.range 126).all (fun i => decide (D t i ≤ D t (i+1))) = true := by
    rcases ht with rfl|rfl|rfl|rfl <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp e x (List.mem_range.mpr hx))

theorem dmono {t : ℕ} (ht : chosen t) {x m : ℕ} (h : x ≤ m) (hm : m ≤ 126) : D t x ≤ D t m := by
  induction m,h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (dstep ht (by omega))

variable {F : Finset (Box 11)}
def clip (F : Finset (Box 11)) (t m : ℕ) :=
  ∑ A, min (rowB (SubBoards F t) A).card (D t m)

def credit (F : Finset (Box 11)) (t i m : ℕ) := clip F t m - D t i * D t m

theorem credit_le (F : Finset (Box 11)) (t i m : ℕ) :
    credit F t i m ≤ (SubBoards F t).card := by
  rw [← row_sum]
  exact (Nat.sub_le ..).trans (sum_le_sum fun _ _ => min_le_left ..)

theorem board_rows (hf : ∀ u ∈ F, u.1.card=7 ∧ u.2.card=7)
    {t m : ℕ} (ht : t ≤ 7) (S : Finset (Face 11)) (hm : 0 < m)
    (hs : ∀ A ∈ S, m ≤ (rowB F A).card) (hc : S.card ≤ 126) :
    ∃ U : Finset (Face 11), D t S.card ≤ U.card ∧
      ∀ A ∈ U, D t m ≤ (rowB (SubBoards F t) A).card := by
  have ha (A) (h : A ∈ S) : A.card = 7 := by
    obtain ⟨B,hB⟩ := card_pos.mp (hm.trans_le (hs A h))
    exact (hf _ (row_mem.mp hB)).1
  refine ⟨∂^[7-t] S,cascade_bound le_rfl ht S ha (hc.trans (by decide)),?_⟩
  intro A h
  obtain ⟨C,hC,hs',he⟩ := mem_shadow_iterate_iff_exists_sdiff.mp h
  have hA := card_le_card hs'
  rw [card_sdiff_of_subset hs',ha _ hC] at he
  obtain ⟨V,hV,hv⟩ := exists_subset_card_eq (hs _ hC)
  have hg (B) (h : B ∈ V) : B.card = 7 := (hf _ (row_mem.mp (hV h))).2
  have hb : V.card ≤ Nat.choose 11 7 := by
    rw [← levels_card]
    exact card_le_card fun _ e => mem_powersetCard.mpr ⟨subset_univ _,hg _ e⟩
  unfold D
  rw [← hv]
  apply (cascade_bound le_rfl ht V hg hb).trans
  apply card_le_card
  intro B hB
  obtain ⟨E,hE,hB',eq⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hB
  have hu := card_le_card hB'
  rw [card_sdiff_of_subset hB',hg _ hE] at eq
  rw [hg _ hE] at hu
  rw [ha _ hC] at hA
  exact row_mem.mpr (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,by change A.card=t;omega⟩,
      mem_powersetCard.mpr ⟨subset_univ _,by change B.card=t;omega⟩⟩,
    ⟨(C,E),row_mem.mp (hV hE),hs',hB'⟩⟩)


theorem upgrade {t i m x : ℕ} (ht : chosen t) (hi : i < 126) (hx : x ≤ m) (hm : m ≤ 126)
    (V : Finset (Face 11)) (hv : D t i ≤ V.card)
    (hv' : ∀ A ∈ V, D t m ≤ (rowB (SubBoards F t) A).card)
    (U : Finset (Face 11)) (hc : D t (i+1) ≤ U.card)
    (hu : ∀ A ∈ U, D t x ≤ (rowB (SubBoards F t) A).card) :
    part i x t + credit F t (i+1) x ≤ credit F t i m := by
  have hs := dstep ht hi
  have hd := dmono ht hx hm
  have aux (z : ℕ) (hz : z ≤ x) :
      D t (i+1) * (D t x - D t z) + clip F t z ≤ clip F t x := by
    have h₀ := dmono ht hz (hx.trans hm)
    have h₁ : ∀ A ∈ U, min (rowB (SubBoards F t) A).card (D t x) = D t x :=
      fun A h => min_eq_right (hu A h)
    have h₂ : ∀ A ∈ U, min (rowB (SubBoards F t) A).card (D t z) = D t z :=
      fun A h => min_eq_right (h₀.trans (hu A h))
    unfold clip
    rw [← sum_add_sum_compl U (fun A => min (rowB (SubBoards F t) A).card (D t z)),
      ← sum_add_sum_compl U (fun A => min (rowB (SubBoards F t) A).card (D t x)),
      sum_congr rfl h₁,sum_congr rfl h₂,sum_const,sum_const,smul_eq_mul,smul_eq_mul,← add_assoc]
    apply Nat.add_le_add _ (sum_le_sum fun _ _ => min_le_min_left _ h₀)
    have := Nat.mul_le_mul_right (D t x - D t z) hc
    rw [Nat.mul_sub] at this ⊢
    rw [Nat.mul_sub] at this
    have := Nat.mul_le_mul_left U.card h₀
    omega
  have zero : D t 0 = 0 := by rcases ht with rfl|rfl|rfl|rfl <;> rfl
  have hbase := aux 0 (Nat.zero_le _)
  rw [zero,Nat.sub_zero] at hbase
  have extra : D t i * (D t m - D t x) + clip F t x ≤ clip F t m := by
    have h₁ : ∀ A ∈ V, min (rowB (SubBoards F t) A).card (D t m) = D t m :=
      fun A h => min_eq_right (hv' A h)
    have h₂ : ∀ A ∈ V, min (rowB (SubBoards F t) A).card (D t x) = D t x :=
      fun A h => min_eq_right (hd.trans (hv' A h))
    unfold clip
    rw [← sum_add_sum_compl V (fun A => min (rowB (SubBoards F t) A).card (D t x)),
      ← sum_add_sum_compl V (fun A => min (rowB (SubBoards F t) A).card (D t m)),
      sum_congr rfl h₁,sum_congr rfl h₂,sum_const,sum_const,smul_eq_mul,smul_eq_mul,← add_assoc]
    apply Nat.add_le_add _ (sum_le_sum fun _ _ => min_le_min_left _ hd)
    have := Nat.mul_le_mul_right (D t m - D t x) hv
    rw [Nat.mul_sub] at this ⊢
    rw [Nat.mul_sub] at this
    have := Nat.mul_le_mul_left V.card hd
    omega
  unfold credit part
  rw [Nat.sub_mul]
  rw [Nat.mul_sub] at extra
  have := Nat.mul_le_mul_right (D t x) hs
  omega

end Ferrers

end PermAllN.Wave93B

