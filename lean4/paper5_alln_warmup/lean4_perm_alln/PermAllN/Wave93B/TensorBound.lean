module
public import PermAllN.Wave93B.Cascade
public import Mathlib.Analysis.MeanInequalities

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

open scoped FinsetFamily
abbrev Box (n : ℕ) := Face n × Face n

def SubBoards (F : Finset (Box n)) (t : ℕ) :=
  (levels n t ×ˢ levels n t).filter fun p => ∃ q ∈ F, p.1 ⊆ q.1 ∧ p.2 ⊆ q.2

def rowB (F : Finset (Box n)) (A : Face n) := F.preimage (fun B => (A,B))
  (fun _ _ _ _ h => (Prod.mk.inj h).2)
def colB (F : Finset (Box n)) (A : Face n) := F.preimage (fun B => (B,A))
  (fun _ _ _ _ h => (Prod.mk.inj h).1)

@[simp] theorem row_mem {F : Finset (Box n)} {A B} : B ∈ rowB F A ↔ (A,B) ∈ F :=
  mem_preimage
@[simp] theorem col_mem {F : Finset (Box n)} {A B} : B ∈ colB F A ↔ (B,A) ∈ F :=
  mem_preimage

theorem row_sum (F : Finset (Box n)) : ∑ A, (rowB F A).card = F.card := by
  rw [card_eq_sum_card_fiberwise (s := F) (t := univ) (f := Prod.fst) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro A _
  apply card_bij (fun B _ => (A,B))
  · simp
  · simp
  · rintro ⟨x,y⟩ h; simp at h;obtain ⟨h,rfl⟩ := h;exact ⟨y,row_mem.mpr h,rfl⟩

theorem col_sum (F : Finset (Box n)) : ∑ A, (colB F A).card = F.card := by
  rw [card_eq_sum_card_fiberwise (s := F) (t := univ) (f := Prod.snd) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro A _
  apply card_bij (fun B _ => (B,A))
  · simp
  · simp
  · rintro ⟨x,y⟩ h; simp at h;obtain ⟨h,rfl⟩ := h;exact ⟨x,col_mem.mpr h,rfl⟩

theorem mink {α β : Type} [Fintype α] (s : Finset β) (f : α → β → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i, |∑ j ∈ s, f i j| ^ p) ^ (1/p) ≤ ∑ j ∈ s, (∑ i, |f i j| ^ p) ^ (1/p) := by
  classical
  have h : 0 < p := by linarith
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow h.ne',Real.zero_rpow (show p⁻¹ ≠ 0 by positivity)]
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (Real.Lp_add_le univ (fun i => f i j) (fun i => ∑ j ∈ s, f i j) hp).trans
      (add_le_add_right ih _)

theorem swap_norm (F : Finset (Box n)) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i, ((rowB F i).card : ℝ) ^ p) ^ (1/p) ≤ ∑ j, ((colB F j).card : ℝ) ^ (1/p) := by
  let f := fun i j => if (i,j) ∈ F then (1 : ℝ) else 0
  have a (i) : |∑ j, f i j| = (rowB F i).card := by
    have eq : univ.filter (fun j => (i,j) ∈ F) = rowB F i := by ext;simp
    simp [f,eq]
  have b (j) : ∑ i, |f i j| ^ p = (colB F j).card := by
    have eq : univ.filter (fun i => (i,j) ∈ F) = colB F j := by ext;simp
    simp [f,apply_ite abs,ite_pow,Real.zero_rpow (by linarith : p ≠ 0),eq]
  simpa only [a,b] using mink univ f hp


set_option maxHeartbeats 1000000 in
theorem power_two_axis {k t : ℕ} (ht : t ≤ k) (F : Finset (Box n))
    (hf : ∀ x ∈ F, x.1.card = k ∧ x.2.card = k) {p c : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c)
    (power : ∀ A : Finset (Face n), (∀ S ∈ A, S.card = k) →
      c * A.card ≤ ((∂^[k-t] A).card : ℝ) ^ p) :
    c^2 * F.card ≤ ((SubBoards F t).card : ℝ)^p := by
  let G := univ.filter fun x : Box n => x.2 ∈ ∂^[k-t] (rowB F x.1)
  have hG (A B : Face n) : (A,B) ∈ G ↔ B ∈ ∂^[k-t] (rowB F A) := by simp [G]
  have hr (A) : rowB G A = ∂^[k-t] (rowB F A) := by ext;simp [hG]
  have h₀ : 0 < p := by linarith
  have h₁ : c * F.card ≤ ∑ i, ((rowB G i).card : ℝ)^p := by
    rw [← row_sum F,Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro i _
    rw [hr]
    exact power _ (fun _ h => (hf _ (row_mem.mp h)).2)
  have h₂ (i) : c * (colB G i).card ≤ ((colB (SubBoards F t) i).card : ℝ)^p := by
    have he (S) (hs : S ∈ colB G i) :
        S.card = k ∧ i.card = t ∧ ∃ T, (S,T) ∈ F ∧ i ⊆ T := by
      obtain ⟨T,hT,hs',e⟩ := mem_shadow_iterate_iff_exists_sdiff.mp ((hG _ _).mp (col_mem.mp hs))
      have hm := hf _ (row_mem.mp hT)
      change S.card = k ∧ T.card = k at hm
      have := card_le_card hs'
      rw [card_sdiff_of_subset hs',hm.2] at e
      exact ⟨hm.1,by omega,T,row_mem.mp hT,hs'⟩
    refine (power _ (fun _ h => (he _ h).1)).trans (Real.rpow_le_rpow (by positivity) ?_ h₀.le)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro A ha
    obtain ⟨S,hs,hsub,e⟩ := mem_shadow_iterate_iff_exists_sdiff.mp ha
    obtain ⟨hx,hy,T,hT,hit⟩ := he _ hs
    have := card_le_card hsub
    rw [card_sdiff_of_subset hsub,hx] at e
    exact col_mem.mpr (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,by change A.card=t;omega⟩,
        mem_powersetCard.mpr ⟨subset_univ _,hy⟩⟩,⟨(S,T),hT,hsub,hit⟩⟩)
  have h₃ : c^(1/p) * (∑ i, ((rowB G i).card : ℝ)^p)^(1/p) ≤ (SubBoards F t).card := by
    refine (mul_le_mul_of_nonneg_left (swap_norm G hp) (by positivity)).trans ?_
    rw [← col_sum (SubBoards F t),Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← Real.mul_rpow hc (by positivity)]
    refine (Real.rpow_le_rpow (by positivity) (h₂ i) (by positivity)).trans_eq ?_
    rw [one_div,Real.rpow_rpow_inv (by positivity) h₀.ne']
  have hnn : 0 ≤ ∑ i, ((rowB G i).card : ℝ)^p := sum_nonneg fun i _ =>
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [← Real.mul_rpow hc hnn,one_div] at h₃
  have h₄ := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hc hnn) _) h₃ h₀.le
  rw [Real.rpow_inv_rpow (mul_nonneg hc hnn) h₀.ne'] at h₄
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₁ hc).trans h₄

end PermAllN.Wave93B

