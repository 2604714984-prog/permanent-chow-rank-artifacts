module

public import PermExit1P2.ForcedDefect
public import PermExit1P2.FourApply

@[expose] public section
noncomputable section
namespace Perm86.P2.Starting
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex

open Initial

theorem space {x : ℝ} (a : FourScale src n (sam/2) c x)
    (nm : n ≤ 2*m) (mn : m ≤ 2*n) (h : |(s:ℝ)-m/2| ≤ sam/2*m/32) :
    Room m s (sam/2) ∧ 0 < s ∧ s+3 < m ∧
    ∀ k t : ℕ, (k=m ∨ k=m-1) → s-1 ≤ t → t < s+3 →
      0 < adjacentSize k t ∧ adjacentSize k t+1 ≤ batch m (sam/2) := by
  obtain ⟨l,_,_,_,p,g⟩ := a.room m nm mn s h
  have w : Room m s (sam/2) :=
    ⟨samHalfRange.1,samHalfRange.2,p,by unfold depth;linarith⟩
  have j := w.numbers.2.2.2.1
  have e := le_abs_self ((s:ℝ)-m/2)
  have f := neg_le_abs ((s:ℝ)-m/2)
  have y := mul_le_mul_of_nonneg_right samHalfRange.2.le (Nat.cast_nonneg (α:=ℝ) m)
  have u := Nat.cast_nonneg (α:=ℝ) ⌊sam/2*m/32⌋₊
  have g₁ : m+4 ≤ 2*s+batch m (sam/2) := by
    exact_mod_cast (show (m:ℝ)+4 ≤ 2*s+batch m (sam/2) by linarith)
  have g₂ : 2*s+9 ≤ m+batch m (sam/2) := by
    exact_mod_cast (show 2*(s:ℝ)+9 ≤ m+batch m (sam/2) by linarith)
  refine ⟨w,l,?_,?_⟩
  · exact_mod_cast (show (s:ℝ)+3 < m by linarith)
  intro k t hk ht ht'
  unfold adjacentSize
  split <;> omega

theorem thin {M : Parent K m} (w : Room m s (sam/2))
    (nm : n ≤ 2*m) (pn : 0 < n) (a : totalMean M ∅ ⌊sam/2*m⌋₊ ≤ sam^2/1024) :
    reserve M (sam/2) 0 ∅ ≤ 1/(8*m:ℝ) ∧ 1/(8*m:ℝ) ≤ 1/(n:ℝ) := by
  have hp := w.rate
  have pm := w.numbers.1
  have hb := w.numbers
  have h : totalMean M ∅ (batch m (sam/2)) ≤ sam^2/1024 :=
    (totalMono M ∅ (by omega) (by omega) (by simp;omega)).trans a
  have hs : 0 < sam := by linarith
  constructor
  · change 32/((sam/2)^2*m)*totalMean M ∅ (batch m (sam/2)) ≤ _
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 32/((sam/2)^2*m))).trans_eq
      (by field_simp;ring)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show n ≤ 8*m by omega))

theorem visible {M : Parent K m} {X : Space K m 1} (a : matchesRank M X)
    (w : Room m s (sam/2)) (h : reserve M (sam/2) 0 ∅ ≤ 1/(8*m:ℝ)) (i : Fin m) :
    ∃ x ∈ X, site x i ≠ 0 := by
  have u := w.numbers
  have q := (reservePin M w (R:=∅) (d:=0) (by simp) (q:=1) (by omega) (by omega)).2.2.trans h
  simp only [compl_empty,card_univ,Fintype.card_fin] at q
  have pm := u.1
  have t := (div_le_div_iff₀ pm (by positivity : 0 < 8*(m:ℝ))).mp q
  have l : M i ∉ slotSpan M ∅ := by
    intro g
    have v : i ∈ zeroSites M ∅ := mem_filter.mpr ⟨by simp,g⟩
    have y : (1:ℝ) ≤ (zeroSites M ∅).card := by
      exact_mod_cast card_pos.mpr (show (zeroSites M ∅).Nonempty from ⟨i,v⟩)
    linarith [mul_le_mul_of_nonneg_right y pm.le]
  obtain ⟨x,hx,_,z⟩ := a.direction l
  exact ⟨x,hx,z⟩
