module

public import PermExit1P2.QuadPairs

@[expose] public section
noncomputable section
namespace Perm86.P2.Quad
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {src : P2NumericInterface} {e : EndPlan src}

def Nested (L : Parent K n) (J : Space K n 2) : Prop :=
  ∀ S U : Flags n, S ⊆ U →
    dim (slotSpan L S)*dim (slotSpan L U) ≤ 4*(rank J (meets U S)+S.card)

theorem nestedDensity {J : Space K n 2} (law : Nested L J)
    (hw : ∀ S, sam*S.card/2 ≤ dim (slotSpan L S)) {S U : Flags n} (h : S ⊆ U) :
    (sam/2)^2*S.card*U.card/4-S.card ≤ rank J (meets U S) := by
  have p : 0 < sam := by linarith [samHalfRange.1]
  have g := mul_le_mul (hw S) (hw U) (by positivity) (by unfold dim;positivity)
  linarith only [g,law S U h]

theorem cThreePos (e : EndPlan src) : 0 < e.quadratic.c₃ := by
  rw [e.interior.1]
  have h := samHalfRange.1
  positivity

def ranks (J : Space K n 2) (U : Flags n) (e : EndPlan src) :=
  (∀ S ⊆ U, e.quadratic.c₃*n*S.card/2 ≤ rank J (meets U S)) ∧
  (∀ S ⊆ U, U.card/(16*e.quadratic.cut) ≤ (S.card:ℝ) →
    (sam/2)^2*S.card^2/8 ≤ rank J (inside S))

theorem retainedRanks {J : Space K n 2} (law : Nested L J)
    (hw : ∀ S, sam*S.card/2 ≤ dim (slotSpan L S))
    (q : QuadScale n e) (R : Flags n) (hr : R.card ≤ q.T) (hn : 2 ≤ n) :
    ∃ H ⊆ Rᶜ, e.quadratic.c₃*H.card ≤ 2*R.card ∧ H.card ≤ q.hMax ∧
      n ≤ (Rᶜ \ H).card+q.T+q.hMax ∧ n ≤ 2*(Rᶜ \ H).card ∧
      ranks (retain (clean J R) (Rᶜ \ H)) (Rᶜ \ H) e := by
  let V := clean J R
  let d := e.quadratic.c₃
  have dp : 0 < d := cThreePos _
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have rt : 2*q.T ≤ n := q.size.1
  have l : (n:ℝ) ≤ 2*Rᶜ.card := by
    exact_mod_cast (show n ≤ 2*Rᶜ.card by rw [card_compl,Fintype.card_fin];omega)
  have h₀ : rank V (meets Rᶜ ∅) = 0 := by
    have hz : meets Rᶜ (∅ : Flags n) = ∅ := by ext; simp [meets]
    rw [hz]
    simp [rank,dim]
  have h₁ : ∀ S ⊆ Rᶜ, d*n*S.card-R.card*(n:ℝ) ≤ rank V (meets Rᶜ S) := by
    intro S hs
    have g := nestedDensity law hw hs
    have u := (rankRestrict (show V ≤ J from inf_le_left) (meets Rᶜ S)).trans
      (add_le_add le_rfl (cleanLoss J R))
    have a := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (sam/2)^2*S.card)
    rcases eq_empty_or_nonempty S with he|he
    · subst S
      simp only [card_empty,Nat.cast_zero,mul_zero,h₀,zero_sub]
      exact neg_nonpos.mpr (by positivity)
    have y : (sam/2)^2*n*S.card/8-S.card ≥ d*n*S.card := (q.touch S.card
      ⟨by exact_mod_cast card_pos.mpr he,by exact_mod_cast (show S.card ≤ n by simpa using card_le_univ S)⟩).1
    linarith only [g,a,u,y]
  obtain ⟨H,hH,hcount,hg⟩ := exceptionChoice Rᶜ (fun S => rank V (meets Rᶜ S))
    (fun H S => rank (retain V (Rᶜ \ H)) (meets (Rᶜ \ H) S)) h₀ h₁
    (fun H _ S _ _ => projectionCost V Rᶜ H S)
  have count : d*H.card ≤ 2*R.card := by
    apply le_of_mul_le_mul_right _ pn
    linarith only [hcount]
  have size : H.card ≤ q.hMax := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ 2*(q.T:ℝ)/d)).mpr
    apply (le_div_iff₀ dp).mpr
    linarith only [count,show (R.card:ℝ) ≤ q.T by exact_mod_cast hr]
  let U := Rᶜ \ H
  have lo : n ≤ U.card+q.T+q.hMax := by
    unfold U
    rw [card_sdiff_of_subset hH,card_compl,Fintype.card_fin]
    omega
  have b : 2*(q.T+q.hMax) ≤ n := q.size.2.2
  have high : U.card ≤ n := by simpa using card_le_univ U
  refine ⟨H,hH,count,size,lo,show n ≤ 2*U.card by omega,?_,?_⟩
  · intro S hs
    exact hg S (hs.trans sdiff_subset) (disjoint_of_subset_right hs disjoint_sdiff_self_right)
  · intro S hs ha
    have sub : inside S ⊆ inside U := fun A h =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans hs⟩
    have p := (rankMono J (show meets S S ⊆ inside S from filter_subset _ _)).trans
      (cleanRank J R U sub)
    have m := q.internal U.card lo high S.card ⟨ha,by exact_mod_cast card_le_card hs⟩
    have f : (R.card:ℝ)*n ≤ q.T*(n:ℝ) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hr) pn.le
    change _ ≤ rank (retain (clean J R) U) (inside S)
    change _ ≤ q.sel.tree.T*(n:ℝ) at f
    linarith only [m,f,p,nestedDensity law hw (Subset.refl S)]

