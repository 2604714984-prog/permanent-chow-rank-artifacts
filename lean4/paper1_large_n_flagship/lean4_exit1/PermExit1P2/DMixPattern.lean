module

public import PermExit1P2.DMixNode
public import PermExit1P2.DOutNormalize

@[expose] public section
noncomputable section
namespace Perm86.P2.DMix
open Real Finset Module Submodule
open Ending Quad
universe u
variable {K : Type u} [Field K] {n m d s j h x D : ℕ} {H U : Flags n}

theorem factorLower {A B H X N : ℝ} (hn : 0 < N) (ha : H < A) (hb : H < B)
    (hN : N/4 ≤ A) (hx : X ∈ Set.Icc 0 H) :
    1-4*H/N ≤ factor A B H X := by
  have hh := hx.1.trans hx.2
  have a : 0 < A := hh.trans_lt ha
  have b : 0 < B := hh.trans_lt hb
  have p : 0 < 1-X/B := sub_pos.mpr ((div_lt_one b).mpr (hx.2.trans_lt hb))
  have q : 0 ≤ 1-(H-X)/A :=
    sub_nonneg.mpr ((div_le_one a).mpr ((sub_le_self _ hx.1).trans ha.le))
  apply le_trans (b:=1-(H-X)/A)
  · apply sub_le_sub_left
    rw [div_le_div_iff₀ a hn]
    linarith only [mul_le_mul_of_nonneg_left hN hh,mul_nonneg hx.1 hn.le]
  rw [factor,le_div_iff₀ p]
  exact mul_le_of_le_one_right q (sub_le_self _ (div_nonneg hx.1 b.le))

theorem weightLower (hn : 0 < n) (hN : (n:ℝ)/4 ≤ (m:ℝ)-d-D)
    (ha : d+D+h ≤ m) (hd : h ≤ d) (hx : x ≤ h) :
    (1-4*D*h/(n:ℝ))*pWeight m d h x ≤ pWeight m (d+D) h x := by
  have hn' : (0:ℝ) < n := by positivity
  have P (j : ℕ) : 0 ≤ pWeight m j h x := by unfold pWeight;positivity
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Nat.cast_succ] at hN ⊢
    have ih' := ih (by linarith) (by omega)
    have q : 1-4*(h:ℝ)/n ≤ factor ((m:ℝ)-(d+D:ℕ)) ((d+D:ℕ)+1) h x := by
      have hh : (d:ℝ)+D+h < m := by exact_mod_cast (show d+D+h<m by omega)
      have hl : (h:ℝ) ≤ d := by exact_mod_cast hd
      apply factorLower hn'
      · push_cast;linarith
      · push_cast;linarith [Nat.cast_nonneg (α:=ℝ) D]
      · push_cast;linarith
      exact ⟨by positivity,by exact_mod_cast hx⟩
    by_cases hz : 1-4*(h:ℝ)/n ≤ 0
    · apply le_trans _ (P _)
      have hh : 4*(h:ℝ)/n ≤ 4*((D:ℝ)+1)*h/n :=
        div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) D,Nat.cast_nonneg (α:=ℝ) h]) hn'.le
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hh,hz]) (P _)
    rw [← Nat.add_assoc,pNext (by omega : h ≤ d+D) (by omega) hx]
    apply le_trans _ (mul_le_mul ih' q (le_of_not_ge hz) (P _))
    conv_rhs => rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (P _)
    have k : 0 ≤ (4*D*h/(n:ℝ))*(4*h/(n:ℝ)) := by positivity
    simp only [div_eq_mul_inv] at k ⊢
    linarith only [k]

theorem payWeight {v z E : ℝ} (hn : 0 < n) (hN : (n:ℝ)/4 ≤ (m:ℝ)-d-D)
    (ha : d+D+h ≤ m) (hd : h ≤ d) (hx : x ≤ h)
    (hv : v ≤ 1) (hz : 0 ≤ z) (he : 0 ≤ E) (cmp : v-E ≤ z) :
    pWeight m d h x*(v-E-4*D*h/(n:ℝ)) ≤ pWeight m (d+D) h x*z := by
  have P (j : ℕ) : 0 ≤ pWeight m j h x := by unfold pWeight;positivity
  have cost : (0:ℝ) ≤ 4*D*h/n := by positivity
  rcases le_total (v-E) 0 with a|a
  · exact (mul_nonpos_of_nonneg_of_nonpos (P _) (by linarith only [cost,a])).trans
      (mul_nonneg (P _) hz)
  apply le_trans _ (mul_le_mul (weightLower hn hN ha hd hx) cmp a (P _))
  conv_rhs => rw [mul_comm (1-_),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (P _)
  linarith only [mul_le_of_le_one_right cost ((sub_le_self v he).trans hv)]

theorem sumTau (V : Space K n s) (H : Flags n) (i : Fin n) :
    ∑ F ∈ H.powerset, tau (part H V (number F)) i ≤ tau V i := by
  let D := H.powerset.image number
  have h : D ⊆ range (timeEnd n) := by
    intro k hk
    obtain ⟨F,_,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (below F)
  apply le_trans _ (tauSum H V i)
  rw [← sum_image (f:=fun k => tau (part H V k) i) (fun _ _ _ _ he => numberInj he)]
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => tau_nonneg _ _)

theorem weightedTau (V : Space K n s) (_hs : H ⊆ U)
    (hn : 0 < U.card) (hm : U.card ≤ 2*(U.card-H.card)) (j : ℕ) :
    ∑ F ∈ H.powerset, pWeight U.card j H.card F.card *
      ((∑ i ∈ U \ H, tau (part H V (number F)) i) /
        ((U.card-H.card:ℕ)*Nat.choose (U.card-H.card) (j-F.card):ℝ)) ≤
          2*((∑ i ∈ U, tau V i)/(U.card*U.card.choose j:ℝ)) := by
  have h₁ : 0 < (U.card:ℝ) := by positivity
  have h₂ : 0 < (↑(U.card-H.card:ℕ):ℝ) := by
    exact_mod_cast (show 0 < U.card-H.card by omega)
  let a (F : Flags n) := ∑ i ∈ U \ H, tau (part H V (number F)) i
  have ha (F : Flags n) : 0 ≤ a F := sum_nonneg fun _ _ => tau_nonneg _ _
  have h : ∑ F ∈ H.powerset, a F ≤ ∑ i ∈ U, tau V i := by
    unfold a
    rw [sum_comm]
    exact (sum_le_sum fun _ _ => sumTau _ _ _).trans
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => tau_nonneg _ _))
  apply le_trans (b:=∑ F ∈ H.powerset,
    a F / ((U.card-H.card:ℕ)*U.card.choose j:ℝ))
  · apply sum_le_sum
    intro F _
    unfold pWeight
    by_cases e : Nat.choose (U.card-H.card) (j-F.card) = 0
    · rw [e,Nat.cast_zero,zero_div,zero_mul]
      exact div_nonneg (ha _) (by positivity)
    have p : (Nat.choose (U.card-H.card) (j-F.card):ℝ) ≠ 0 := by exact_mod_cast e
    rw [div_mul_div_comm,mul_comm (↑(_ : ℕ):ℝ) (∑ _ ∈ U \ H, _),
      ← mul_assoc,mul_comm (↑(_ : ℕ):ℝ) (↑(U.card-H.card:ℕ):ℝ),mul_div_mul_right _ _ p]
  rw [← sum_div,div_mul_eq_div_div,div_mul_eq_div_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (div_le_div_of_nonneg_right h h₂.le)
  rw [← mul_div_assoc,div_le_div_iff₀ h₂ h₁]
  have t : (U.card:ℝ) ≤ 2*↑(U.card-H.card:ℕ) := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_left t
    (show 0 ≤ ∑ i ∈ U, tau V i from sum_nonneg fun _ _ => tau_nonneg _ _)]
