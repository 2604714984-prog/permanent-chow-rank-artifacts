module
public import PermAllN.Wave93B.Residual

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

open scoped FinsetFamily
set_option maxHeartbeats 1000000 in
theorem power_small {k t : ℕ} (ht : t ≤ k) (F : Finset (Box n))
    (hf : ∀ x ∈ F, x.1.card = k ∧ x.2.card = k) {p c : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c)
    (power : ∀ A : Finset (Face n), (∀ S ∈ A, S.card = k) →
      A.card ≤ F.card → c * A.card ≤ ((∂^[k-t] A).card : ℝ) ^ p) :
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
    apply power _ (fun _ h => (hf _ (row_mem.mp h)).2)
    rw [← row_sum F]
    exact single_le_sum (f := fun j => (rowB F j).card) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h₂ (i) : c * (colB G i).card ≤ ((colB (SubBoards F t) i).card : ℝ)^p := by
    have he (S) (hs : S ∈ colB G i) :
        S.card = k ∧ i.card = t ∧ ∃ T, (S,T) ∈ F ∧ i ⊆ T := by
      obtain ⟨T,hT,hs',e⟩ := mem_shadow_iterate_iff_exists_sdiff.mp ((hG _ _).mp (col_mem.mp hs))
      have hm := hf _ (row_mem.mp hT)
      change S.card = k ∧ T.card = k at hm
      have := card_le_card hs'
      rw [card_sdiff_of_subset hs',hm.2] at e
      exact ⟨hm.1,by omega,T,row_mem.mp hT,hs'⟩
    have hs : colB G i ⊆ F.image Prod.fst := by
      intro S hS
      obtain ⟨T,hT,_⟩ := (he _ hS).2.2
      exact mem_image.mpr ⟨_,hT,rfl⟩
    refine (power _ (fun _ h => (he _ h).1) ((card_le_card hs).trans card_image_le)).trans (Real.rpow_le_rpow (by positivity) ?_ h₀.le)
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

def FitsPower (n k t p q x R : ℕ) : Bool :=
  (List.range (R + 1)).all (fun i =>
    decide ((cascade n k t x)^q * i^p ≤ (cascade n k t i)^q * x^p))

theorem single_small {k t p q x R : ℕ} (ht : t ≤ k) (hp : 0 < p) (hx : 0 < x)
    (he : FitsPower n k t p q x R) (A : Finset (Face n)) (ha : ∀ S ∈ A, S.card = k) (hr : A.card ≤ R) :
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

theorem board_small {k t p q x R s : ℕ} (ht : t ≤ k) (hp : 0 < p) (hq : p ≤ q) (hx : 0 < x)
    (he : FitsPower n k t p q x R)
    (hb : s^q * (x^2)^p < (cascade n k t x ^ 2)^q * R^p)
    {F : Finset (Box n)} (hf : ∀ u ∈ F, u.1.card = k ∧ u.2.card = k) (hr : R ≤ F.card) :
    s+1 ≤ (SubBoards F t).card := by
  obtain ⟨G,hg,heq⟩ := exists_subset_card_eq hr
  have hg' : SubBoards G t ⊆ SubBoards F t := by
    intro B h
    obtain ⟨ht,u,hu,ha,hb⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ht,u,hg hu,ha,hb⟩
  apply le_trans _ (card_le_card hg')
  let d := cascade n k t x
  let z := (q : ℝ)/p
  have hz : 1 ≤ z := (one_le_div (by positivity)).mpr (by exact_mod_cast hq)
  have e := power_small ht G (fun u h => hf _ (hg h)) hz (by positivity)
    (fun A h ha => single_small ht hp hx he A h (ha.trans heq.le))
  change ((d : ℝ)^z / x)^2 * (G.card : ℝ) ≤ ((SubBoards G t).card : ℝ)^z at e
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at e
  have g := pow_le_pow_left₀ (by positivity) e p
  have r (a : ℕ) : ((a : ℝ)^z)^p = (a : ℝ)^q := by
    rw [← Real.rpow_mul_natCast (by positivity),show z * p = (q : ℝ) from div_mul_cancel₀ _ (by positivity),Real.rpow_natCast]
  rw [mul_pow,mul_pow,pow_right_comm ((d : ℝ)^z),r,r,← pow_mul, mul_comm q, pow_mul] at g
  have hu : (d^2)^q * G.card^p ≤ (SubBoards G t).card^q * (x^2)^p := by exact_mod_cast g
  by_contra! h
  exact hb.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left heq.ge p)).trans (hu.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show (SubBoards G t).card ≤ s by omega) q))))

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] {L : I → Parent K n} {w : I → K}
theorem floor_small (h : TrueTable w L) (P : Finset I) {j k t p q x R s : ℕ}
    (hj : j+k=n) (hr : R ≤ residual L P j)
    (ht : t ≤ k) (hp : 0 < p) (hq : p ≤ q) (hx : 0 < x)
    (he : FitsPower n k t p q x R)
    (hb : s^q * (x^2)^p < (cascade n k t x ^ 2)^q * R^p) :
    s+1 ≤ residual L P (n-t) := by
  have hc : R ≤ (cornersB (chartSpace L P j k)).card := by rw [cornersB_card,chart_dim h _ hj];exact hr
  exact (board_small ht hp hq hx he hb board_sizes hc).trans (descend_card h P hj ht)

end PermAllN.Wave93B

