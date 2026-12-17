module

public import PermExit1P2.Drift

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

def localGap (m u : ℝ) (yes no : ℕ → ℝ) (j : ℕ) :=
  mixMean ((u+j)/m) (yes j) (no j)

/-- 前件逐层给出两个孩子的一步损失、非零方向乘法及两个系数。 -/
structure ReadBand (m u ε : ℝ) (b : ℕ) (yes no : ℕ → ℝ) : Prop where
  positive : 0 < m
  error : 0 ≤ ε
  width : 1 ≤ b
  coeff : ∀ j < b, m/3 ≤ u+j ∧ m/3 ≤ m-u-j-1
  children : ∀ j < b, 0 ≤ yes (j+1)-yes j+ε ∧ 0 ≤ no (j+1)-no j+ε
  cross : ∀ j < b, no j ≤ yes (j+1)

variable {m u ε : ℝ} {b : ℕ} {yes no : ℕ → ℝ}

theorem ReadBand.step (h : ReadBand m u ε b yes no) (j : ℕ) (hj : j < b) :
    let a := yes (j+1)-yes j+ε
    let d := no (j+1)-no j+ε
    a+d ≤ 3*(localGap m u yes no (j+1) - localGap m u yes no j+ε) := by
  obtain ⟨hi,ho⟩ := h.coeff j hj
  obtain ⟨ha,hd⟩ := h.children j hj
  have hh := h.cross j hj
  have hp := h.positive
  dsimp only [localGap,mixMean]
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hi ha, mul_le_mul_of_nonneg_right ho hd,
    hh,h.error]

theorem ReadBand.segment (h : ReadBand m u ε b yes no) (k : ℕ) (hk : k ≤ b) :
    let a := yes k-yes 0+k*ε
    let d := no k-no 0+k*ε
    0 ≤ a ∧ 0 ≤ d ∧ a+d ≤ 3*(localGap m u yes no k-localGap m u yes no 0+k*ε) := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a,d,e⟩ := ih (by omega)
    obtain ⟨i,j⟩ := h.children k hk
    have g := h.step k hk
    dsimp only at g
    push_cast
    refine ⟨?_,?_,?_⟩ <;> linarith

theorem ReadBand.monotoneShift (h : ReadBand m u ε b yes no) (i k : ℕ)
    (hi : i ≤ k) (hk : k ≤ b) :
    localGap m u yes no i+i*ε ≤ localGap m u yes no k+k*ε := by
  induction k, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    obtain ⟨a,d⟩ := h.children k hk
    have g := h.step k hk
    dsimp only at g
    push_cast
    linarith [ih (by omega)]

theorem ReadBand.basic (h : ReadBand m u ε b yes no) :
    let D := localGap m u yes no b-localGap m u yes no 0
    let E := D+(2*b+4)*ε
    0 ≤ D+b*ε ∧ 0 ≤ E ∧ max (-(yes 0-no 0)) 0 ≤ 3*E ∧
      |(yes b-no b)-(yes 0-no 0)| ≤ 8*E := by
  obtain ⟨a,d,e⟩ := h.segment b le_rfl
  have h₁ := h.monotoneShift 1 b h.width le_rfl
  obtain ⟨_,z,w⟩ := h.segment 1 h.width
  have c := h.cross 0 h.width
  have g := mul_nonneg (Nat.cast_nonneg b) h.error
  dsimp only
  norm_num only [Nat.cast_one,Nat.reduceAdd] at h₁ z w c
  refine ⟨?_,?_,max_le ?_ ?_,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [h.error]

theorem ReadBand.expected (h : ReadBand m u ε b yes no) {n : ℝ}
    (hn : 0 < n) (hm : n/2 ≤ m) (hu : m ≤ n) :
    let H := localGap m u yes no b-localGap m u yes no 0+(2*b+4)*ε
    mixMean (u/m) (yes b-yes 0+(2*b+4)*ε) (no b-no 0+(2*b+4)*ε) ≤
      (1+22*b/n)*H - b*max (yes 0-no 0) 0/n := by
  obtain ⟨_,hp,ha,hd⟩ := h.basic
  apply readDrift hn (Nat.cast_nonneg b) hm hu hp ha hd
  simpa only [localGap,Nat.cast_zero,add_zero] using
    readIdentity m u b (yes 0) (no 0) (yes b) (no b) ((2*b+4)*ε)
