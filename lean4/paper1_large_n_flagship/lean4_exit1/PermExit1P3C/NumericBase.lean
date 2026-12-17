module

public import PermExit1P3C.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace PermExit1P3C

open scoped BigOperators

/-! ### Zero-universe numerical foundations (shared + unweighted only, no universe variables) -/

/-- Single-board cost factor `L_n = n^32 * 9^(⌊√n⌋ + 1)`. -/
def L_n_cost (n : ℕ) : ℕ := n ^ 32 * 9 ^ (Nat.sqrt n + 1)

/-- Tail coefficient `TailCoeff(n, d) = (G_n - d) * choose(r + a - 1, a) / C_a^2` in `ℚ`. -/
def TailCoeff (n d : ℕ) : ℚ :=
  let r := n / 2
  let a := 39 * n / 100
  ((G n : ℚ) - (d : ℚ)) * ((Nat.choose (Nat.pred (r + a)) a : ℕ) : ℚ) /
    (((Cbin n a : ℕ) : ℚ) ^ 2)

/-- Single-arm board scale witness `BoardScale n p ℓ : Type 0`. -/
structure BoardScale (n p ℓ : ℕ) : Type 0 where
  degrees : p + 2 = ℓ ∧ 5 ≤ p ∧ p + 5 ≤ n
  short : ∀ g ∈ ({1, 2, 3} : Finset ℕ), 100 * Nat.choose (n - g) (p - 1) > Cbin n p
  products : ∀ e ∈ ({3, 5} : Finset ℕ), 100 * Nat.choose (n - e) p ≥ 2 * Cbin n p
  inject : n < (n - p - 1) ^ 2 ∧ n < (n - p) ^ 2
  board : let b₀ := Nat.sqrt n + 1; n < b₀ ^ 2 ∧ b₀ ^ 2 ≤ 4 * n ∧ b₀ ≤ n - p
  hit : ∀ i < Nat.sqrt n + 1, 3 * (n - p - i) ≥ n - i ∧ 0 < n - i
  mass : Cbin n ℓ ≤ 2 * Cbin n p ∧ Cbin n p ≤ Cbin n ℓ
  cost : 100 * n ^ 5 * (4 * n ^ 7 * (n ^ 4 + 1) + 3) ≤ n ^ 32

/-- Local numerical witness supplied by the upstream `P2 / P3_Core.scale6` plan (zero free universes). -/
structure LocalNumericData (c0 C_big : ℝ) (rem : ℕ → ℝ) (N0 : ℕ) (n : ℕ) : Type 0 where
  large : N0 ≤ n
  margin : |rem n| < c0 / 6
  room : (n : ℝ) > 1 / c0
  coarse_absorb :
    ((Nat.ceil (4 * (n : ℝ) ^ ((3 : ℝ) / 4)) : ℕ) : ℝ) * C_big * Real.log (n : ℝ) / (n : ℝ) ≤
      (n : ℝ) ^ (-(1 : ℝ) / 8) / 2
  reflection : ∀ s : ℕ, s + 2 ≤ n →
    |(s : ℝ) - (n : ℝ) / 2| ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 4) + 2 →
    |((n - s - 2 : ℕ) : ℝ) - (n : ℝ) / 2| ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 4) + 4

/-- Named upstream numerical plan interface replacing `P3_Core.scale6` / `chosenPlan`
without extra assumptions (strictly `Type 0`, zero free universes). -/
structure UpstreamNumericPlan : Type 0 where
  N0 : ℕ
  hN0 : 3 ≤ N0
  c0 : ℝ
  hc0 : 0 < c0
  C_big : ℝ
  hC_big : 0 ≤ C_big
  remainder : ℕ → ℝ
  at_large : ∀ n : ℕ, N0 ≤ n → LocalNumericData c0 C_big remainder N0 n

/-! ### Unweighted endpoints, aligned window heads, and exact source lists -/

/-- Half-degree `r = ⌊n / 2⌋`. -/
def midR (n : ℕ) : ℕ := n / 2

/-- Complementary endpoints `(ℓ₀, ℓ₁)` according to `n mod 4`. -/
def endDeg (n : ℕ) (α : ArmT) : ℕ :=
  let r := midR n
  match n % 4, α with
  | 0, .ordArm => r - 1
  | 0, .tagArm => r + 1
  | 1, .ordArm => r
  | 1, .tagArm => r + 1
  | 2, .ordArm => r
  | 2, .tagArm => r
  | _, .ordArm => r + 1
  | _, .tagArm => r

/-- Common endpoint dimension `d = C(n, ℓ₀) = C(n, ℓ₁)`. -/
def endDim (n : ℕ) : ℕ := Cbin n (endDeg n .ordArm)

/-- Last source degree `p_α = ℓ_α - 2` on arm `α`. -/
def lastSrc (n : ℕ) (α : ArmT) : ℕ := endDeg n α - 2

/-- Round `x` upward by at most `1` to match the parity of `target`. -/
def alignUp (x target : ℕ) : ℕ :=
  if x % 2 = target % 2 then x else x + 1

/-- Band radius `u = ⌈4 n^(3/4)⌉`. -/
noncomputable def uRad (n : ℕ) : ℕ := Nat.ceil (4 * (n : ℝ) ^ ((3 : ℝ) / 4))

/-- Narrow-band radius `v = ⌈√(20 n log n)⌉`. -/
noncomputable def vRad (n : ℕ) : ℕ := Nat.ceil (Real.sqrt (20 * (n : ℝ) * Real.log (n : ℝ)))

/-- Band entrance `s_α = align↑(r - u, ℓ_α)`. -/
noncomputable def headDeg (n : ℕ) (α : ArmT) : ℕ :=
  alignUp (midR n - uRad n) (endDeg n α)

/-- Narrow-band entrance `s'_α = align↑(r - v, ℓ_α)`. -/
noncomputable def narrowHeadDeg (n : ℕ) (α : ArmT) : ℕ :=
  alignUp (midR n - vRad n) (endDeg n α)

/-- Width cut `t_cut = ⌊39 n / 100⌋`. -/
def tCut (n : ℕ) : ℕ := 39 * n / 100

/-- Parity-aligned cut `t_α = align↑(t_cut, ℓ_α)`. -/
def cutDeg (n : ℕ) (α : ArmT) : ℕ := alignUp (tCut n) (endDeg n α)

/-- Source list `L_α = {j < ℓ_α | j ≡ ℓ_α mod 2}`. -/
def armSources (n : ℕ) (α : ArmT) : Finset ℕ :=
  (Finset.range (endDeg n α)).filter (fun j => j % 2 = endDeg n α % 2)

/-- Early sources `j < t_α` on arm `α`. -/
def earlySources (n : ℕ) (α : ArmT) : Finset ℕ :=
  (armSources n α).filter (fun j => j < cutDeg n α)

/-- Late sources `t_α ≤ j < ℓ_α` on arm `α`. -/
def lateSources (n : ℕ) (α : ArmT) : Finset ℕ :=
  (armSources n α).filter (fun j => cutDeg n α ≤ j)

/-- Active band sources `s_α ≤ j < ℓ_α` on arm `α`. -/
noncomputable def bandSources (n : ℕ) (α : ArmT) : Finset ℕ :=
  (armSources n α).filter (fun j => headDeg n α ≤ j)

/-- Off-band sources `j < s_α` on arm `α`. -/
noncomputable def offBandSources (n : ℕ) (α : ArmT) : Finset ℕ :=
  (armSources n α).filter (fun j => j < headDeg n α)

/-- Narrow-band sources `s'_α ≤ j < ℓ_α` on arm `α`. -/
noncomputable def narrowBandSources (n : ℕ) (α : ArmT) : Finset ℕ :=
  (armSources n α).filter (fun j => narrowHeadDeg n α ≤ j)

/-- Off-narrow-band sources `j < s'_α` on arm `α`. -/
noncomputable def offNarrowSources (n : ℕ) (α : ArmT) : Finset ℕ :=
  (armSources n α).filter (fun j => j < narrowHeadDeg n α)

theorem alignUp_le (x target : ℕ) : x ≤ alignUp x target ∧ alignUp x target ≤ x + 1 := by
  unfold alignUp
  split_ifs <;> omega

theorem alignUp_mod2 (x target : ℕ) : alignUp x target % 2 = target % 2 := by
  unfold alignUp
  split_ifs with h
  · exact h
  · omega

theorem alignUp_mono {x y target : ℕ} (h : x ≤ y) : alignUp x target ≤ alignUp y target := by
  unfold alignUp
  split_ifs with h1 h2 <;> omega

theorem endDeg_add (n : ℕ) (hn : 3 ≤ n) :
    endDeg n .ordArm + endDeg n .tagArm = n := by
  unfold endDeg midR
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> simp [h] <;> omega

theorem endDeg_tag_odd (n : ℕ) (_hn : 3 ≤ n) : Odd (endDeg n .tagArm) := by
  rw [Nat.odd_iff]
  unfold endDeg midR
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> simp [h] <;> omega

theorem endDim_eq (n : ℕ) (hn : 3 ≤ n) (α : ArmT) :
    Cbin n (endDeg n α) = endDim n := by
  cases α with
  | ordArm => rfl
  | tagArm =>
    unfold endDim Cbin
    have hsum := endDeg_add n hn
    have hle : endDeg n .ordArm ≤ n := by omega
    have hsub : n - endDeg n .ordArm = endDeg n .tagArm := by omega
    rw [← hsub, Nat.choose_symm hle]

theorem endDim_pos (n : ℕ) (hn : 3 ≤ n) : 0 < endDim n := by
  unfold endDim Cbin
  apply Nat.choose_pos
  have := endDeg_add n hn
  omega

/-! ### Exact combinatorial identity `∑_{α, j ∈ L_α} C_j + d = G_n` across all 4 residue classes -/

theorem sum_even_odd_choose (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ (Finset.range (n + 1)).filter (fun j => j % 2 = 0), Nat.choose n j) = 2 ^ (n - 1) ∧
    (∑ j ∈ (Finset.range (n + 1)).filter (fun j => j % 2 = 1), Nat.choose n j) = 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      constructor <;> decide
    | succ k =>
      obtain ⟨heven, hodd⟩ := ih (by omega)
      -- Total sum of `choose (k+2)` is `2^(k+2)` and alternating sum via Pascal gives even = odd
      have hsplit_ev : ∀ j, j ∈ (Finset.range (k + 3)).filter (fun j => j % 2 = 0) ↔
          j = 0 ∨ (1 ≤ j ∧ j ≤ k + 2 ∧ j % 2 = 0) := by
        intro j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      have htot :
          (∑ j ∈ (Finset.range (k + 3)).filter (fun j => j % 2 = 0), Nat.choose (k + 2) j) +
          (∑ j ∈ (Finset.range (k + 3)).filter (fun j => j % 2 = 1), Nat.choose (k + 2) j) =
            2 ^ (k + 2) := by
        have hdisj : Disjoint ((Finset.range (k + 3)).filter (fun j => j % 2 = 0))
            ((Finset.range (k + 3)).filter (fun j => j % 2 = 1)) := by
          rw [Finset.disjoint_filter]; intro j _ h0 h1; omega
        rw [← Finset.sum_union hdisj]
        have hunion : ((Finset.range (k + 3)).filter (fun j => j % 2 = 0)) ∪
            ((Finset.range (k + 3)).filter (fun j => j % 2 = 1)) = Finset.range (k + 3) := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
        rw [hunion, Nat.sum_range_choose]
      -- Compute odd sum directly by Pascal: each odd `j = 2t + 1` satisfies
      -- `choose (k+2) (2t+1) = choose (k+1) (2t) + choose (k+1) (2t+1)`
      have hodd_step :
          (∑ j ∈ (Finset.range (k + 3)).filter (fun j => j % 2 = 1), Nat.choose (k + 2) j) =
            (∑ j ∈ (Finset.range (k + 2)).filter (fun j => j % 2 = 0), Nat.choose (k + 1) j) +
            (∑ j ∈ (Finset.range (k + 2)).filter (fun j => j % 2 = 1), Nat.choose (k + 1) j) := by
        have hpas : ∀ j ∈ (Finset.range (k + 3)).filter (fun j => j % 2 = 1),
            Nat.choose (k + 2) j = Nat.choose (k + 1) (j - 1) + Nat.choose (k + 1) j := by
          intro j hj
          have h1 : j % 2 = 1 := (Finset.mem_filter.mp hj).2
          have hjpos : 1 ≤ j := by omega
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
          simp [Nat.choose_succ_succ]
        rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib]
        congr 1
        · -- Bijection `j ↦ j - 1` from odd in `range (k+3)` to even in `range (k+2)`
          -- Note if `k+2` is odd then `j = k+2` gives `j - 1 = k+1` which is even and in `range (k+2)`.
          -- If `k+2` is even then max odd is `k+1`, giving `k` which is even and in `range (k+2)`.
          refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            omega
          · intro j₁ hj₁ j₂ hj₂ hEq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
            dsimp only at hEq
            omega
          · intro a ha
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
            refine ⟨a + 1, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
            omega
          · intro j _; rfl
        · -- Odd `j` in `range (k+3)` vs `range (k+2)`: extra element `j = k+2` has `choose (k+1) (k+2) = 0`
          symm
          refine Finset.sum_subset ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            omega
          · intro j hj hnot
            simp only [Finset.mem_filter, Finset.mem_range] at hj hnot
            have hEq : j = k + 2 := by omega
            subst hEq
            exact Nat.choose_eq_zero_of_lt (by omega)
      rw [heven, hodd] at hodd_step
      have hpow : 2 ^ (k + 1 - 1) + 2 ^ (k + 1 - 1) = 2 ^ (k + 1) := by
        have : k + 1 - 1 = k := by omega
        rw [this, pow_succ]
        ring
      have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
        rw [pow_succ]; ring
      have hodd_val : (∑ j ∈ (Finset.range (k + 3)).filter (fun j => j % 2 = 1), Nat.choose (k + 2) j) =
          2 ^ (k + 1) := by omega
      change (∑ j ∈ (Finset.range (k + 3)).filter (fun j => j % 2 = 0), Nat.choose (k + 2) j) = 2 ^ (k + 1) ∧
        (∑ j ∈ (Finset.range (k + 3)).filter (fun j => j % 2 = 1), Nat.choose (k + 2) j) = 2 ^ (k + 1)
      exact ⟨by omega, hodd_val⟩

theorem sum_lower_choose_odd_n (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), Nat.choose (2 * r + 1) j = 2 ^ (2 * r) := by
  have htot := Nat.sum_range_choose (2 * r + 1)
  have hsplit : Finset.range (2 * r + 2) =
      Finset.range (r + 1) ∪ (Finset.range (r + 1)).image (fun j => 2 * r + 1 - j) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hx
      by_cases h : x < r + 1
      · exact Or.inl h
      · exact Or.inr ⟨2 * r + 1 - x, by omega, by omega⟩
    · rintro (h | ⟨y, hy, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range (r + 1))
      ((Finset.range (r + 1)).image (fun j => 2 * r + 1 - j)) := by
    rw [Finset.disjoint_left]
    intro x hx hmem
    rw [Finset.mem_range] at hx
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨y, hy, rfl⟩
    rw [Finset.mem_range] at hy
    omega
  rw [hsplit, Finset.sum_union hdisj] at htot
  have hsymm :
      ∑ j ∈ (Finset.range (r + 1)).image (fun j => 2 * r + 1 - j), Nat.choose (2 * r + 1) j =
        ∑ j ∈ Finset.range (r + 1), Nat.choose (2 * r + 1) j := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      exact Nat.choose_symm (by omega)
    · intro a ha b hb hEq
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at hEq
      omega
  rw [hsymm] at htot
  have hpow : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by rw [pow_succ]; ring
  omega

theorem armSources_mass (n : ℕ) (hn : 3 ≤ n) :
    (∑ α : ArmT, ∑ j ∈ armSources n α, Cbin n j) + endDim n = G n := by
  rw [ArmT.sum_eq]
  unfold armSources endDim Cbin G
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h4 | h4 | h4 | h4
  · -- `n = 2*r` with `r` even, `ℓ₀ = r - 1` (odd), `ℓ₁ = r + 1` (odd)
    set r := n / 2
    have hn2r : n = 2 * r := by omega
    have hrend0 : endDeg n .ordArm = r - 1 := by unfold endDeg midR; simp [h4, r]
    have hrend1 : endDeg n .tagArm = r + 1 := by unfold endDeg midR; simp [h4, r]
    have hodd0 : (r - 1) % 2 = 1 := by omega
    have hodd1 : (r + 1) % 2 = 1 := by omega
    rw [hrend0, hrend1, hodd0, hodd1]
    have hall := (sum_even_odd_choose n (by omega)).2
    -- Split `odd j ≤ 2r` into `{odd j < r - 1}`, `{r - 1}`, `{r + 1}`, `{odd j > r + 1}`
    let S_low := (Finset.range (r - 1)).filter (fun j => j % 2 = 1)
    let S_high := S_low.image (fun j => n - j)
    have hS1 : (Finset.range (r + 1)).filter (fun j => j % 2 = 1) = insert (r - 1) S_low := by
      ext j
      simp only [S_low, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      omega
    have hnot_low : r - 1 ∉ S_low := by simp [S_low]
    have hS_high_sum : ∑ j ∈ S_high, Nat.choose n j = ∑ j ∈ S_low, Nat.choose n j := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjlt : j < r - 1 := (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
        exact Nat.choose_symm (by omega)
      · intro a ha b hb hEq
        simp only [Finset.mem_coe, S_low, Finset.mem_filter, Finset.mem_range] at ha hb
        dsimp only at hEq
        omega
    have hall_set : (Finset.range (n + 1)).filter (fun j => j % 2 = 1) =
        insert (r - 1) (insert (r + 1) (S_low ∪ S_high)) := by
      ext j
      simp only [S_low, S_high, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hjlt, hjodd⟩
        by_cases h1 : j = r - 1
        · exact Or.inl h1
        · by_cases h2 : j = r + 1
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : j < r - 1
            · exact Or.inr (Or.inr (Or.inl ⟨h3, hjodd⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨n - j, ⟨by omega, by omega⟩, by omega⟩))
      · rintro (rfl | rfl | ⟨h1, h2⟩ | ⟨y, ⟨hy1, hy2⟩, rfl⟩) <;> refine ⟨by omega, by omega⟩
    have hdisj_lh : Disjoint S_low S_high := by
      rw [Finset.disjoint_left]
      intro j hj hmem
      simp only [S_low, S_high, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hj hmem
      rcases hmem with ⟨y, ⟨hy, _⟩, rfl⟩
      omega
    have hnot1 : r + 1 ∉ S_low ∪ S_high := by
      simp only [S_low, S_high, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
        Finset.mem_image, not_or, not_and, not_exists]
      refine ⟨fun h => by omega, fun y hy hEq => by omega⟩
    have hnot2 : r - 1 ∉ insert (r + 1) (S_low ∪ S_high) := by
      simp only [S_low, S_high, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_range, Finset.mem_image, not_or, not_and, not_exists]
      refine ⟨by omega, fun h => by omega, fun y hy hEq => by omega⟩
    rw [hall_set, Finset.sum_insert hnot2, Finset.sum_insert hnot1, Finset.sum_union hdisj_lh,
      hS_high_sum] at hall
    have hsymm_mid : Nat.choose n (r + 1) = Nat.choose n (r - 1) := by
      have : n - (r - 1) = r + 1 := by omega
      rw [← this, Nat.choose_symm (by omega)]
    rw [hS1, Finset.sum_insert hnot_low]
    rw [hsymm_mid] at hall
    change ∑ j ∈ S_low, Nat.choose n j + (Nat.choose n (r - 1) + ∑ j ∈ S_low, Nat.choose n j) +
      Nat.choose n (r - 1) = 2 ^ Nat.pred n
    have hpred : Nat.pred n = n - 1 := rfl
    rw [hpred]
    omega
  · -- `n = 2*r + 1` with `r` even, `ℓ₀ = r` (even), `ℓ₁ = r + 1` (odd)
    set r := n / 2
    have hn2r : n = 2 * r + 1 := by omega
    have hrend0 : endDeg n .ordArm = r := by unfold endDeg midR; simp [h4, r]
    have hrend1 : endDeg n .tagArm = r + 1 := by unfold endDeg midR; simp [h4, r]
    have hev0 : r % 2 = 0 := by omega
    have hodd1 : (r + 1) % 2 = 1 := by omega
    rw [hrend0, hrend1, hev0, hodd1]
    have hdisj : Disjoint ((Finset.range r).filter (fun j => j % 2 = 0))
        ((Finset.range (r + 1)).filter (fun j => j % 2 = 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2
      omega
    rw [← Finset.sum_union hdisj]
    have hunion : ((Finset.range r).filter (fun j => j % 2 = 0)) ∪
        ((Finset.range (r + 1)).filter (fun j => j % 2 = 1)) = Finset.range r := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hunion, ← Finset.sum_range_succ, hn2r, sum_lower_choose_odd_n r]
    have hpred : Nat.pred (2 * r + 1) = 2 * r := rfl
    rw [hpred]
  · -- `n = 2*r` with `r` odd, `ℓ₀ = r` (odd), `ℓ₁ = r` (odd)
    set r := n / 2
    have hn2r : n = 2 * r := by omega
    have hrend0 : endDeg n .ordArm = r := by unfold endDeg midR; simp [h4, r]
    have hrend1 : endDeg n .tagArm = r := by unfold endDeg midR; simp [h4, r]
    have hodd : r % 2 = 1 := by omega
    rw [hrend0, hrend1, hodd]
    have hall := (sum_even_odd_choose n (by omega)).2
    let S_low := (Finset.range r).filter (fun j => j % 2 = 1)
    let S_high := S_low.image (fun j => n - j)
    have hS_high_sum : ∑ j ∈ S_high, Nat.choose n j = ∑ j ∈ S_low, Nat.choose n j := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjlt : j < r := (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
        exact Nat.choose_symm (by omega)
      · intro a ha b hb hEq
        simp only [Finset.mem_coe, S_low, Finset.mem_filter, Finset.mem_range] at ha hb
        dsimp only at hEq
        omega
    have hall_set : (Finset.range (n + 1)).filter (fun j => j % 2 = 1) =
        insert r (S_low ∪ S_high) := by
      ext j
      simp only [S_low, S_high, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hjlt, hjodd⟩
        by_cases h1 : j = r
        · exact Or.inl h1
        · by_cases h2 : j < r
          · exact Or.inr (Or.inl ⟨h2, hjodd⟩)
          · exact Or.inr (Or.inr ⟨n - j, ⟨by omega, by omega⟩, by omega⟩)
      · rintro (rfl | ⟨h1, h2⟩ | ⟨y, ⟨hy1, hy2⟩, rfl⟩) <;> refine ⟨by omega, by omega⟩
    have hdisj_lh : Disjoint S_low S_high := by
      rw [Finset.disjoint_left]
      intro j hj hmem
      simp only [S_low, S_high, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hj hmem
      rcases hmem with ⟨y, ⟨hy, _⟩, rfl⟩
      omega
    have hnot : r ∉ S_low ∪ S_high := by
      simp only [S_low, S_high, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
        Finset.mem_image, not_or, not_and, not_exists]
      refine ⟨fun h => by omega, fun y hy hEq => by omega⟩
    rw [hall_set, Finset.sum_insert hnot, Finset.sum_union hdisj_lh, hS_high_sum] at hall
    have hpred : Nat.pred n = n - 1 := rfl
    rw [hpred]
    change ∑ j ∈ S_low, Nat.choose n j + ∑ j ∈ S_low, Nat.choose n j + Nat.choose n r = 2 ^ (n - 1)
    omega
  · -- `n = 2*r + 1` with `r` odd, `ℓ₀ = r + 1` (even), `ℓ₁ = r` (odd)
    set r := n / 2
    have hn2r : n = 2 * r + 1 := by omega
    have hrend0 : endDeg n .ordArm = r + 1 := by unfold endDeg midR; simp [h4, r]
    have hrend1 : endDeg n .tagArm = r := by unfold endDeg midR; simp [h4, r]
    have hev0 : (r + 1) % 2 = 0 := by omega
    have hodd1 : r % 2 = 1 := by omega
    rw [hrend0, hrend1, hev0, hodd1]
    have hdisj : Disjoint ((Finset.range (r + 1)).filter (fun j => j % 2 = 0))
        ((Finset.range r).filter (fun j => j % 2 = 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2
      omega
    rw [← Finset.sum_union hdisj]
    have hunion : ((Finset.range (r + 1)).filter (fun j => j % 2 = 0)) ∪
        ((Finset.range r).filter (fun j => j % 2 = 1)) = Finset.range r := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      omega
    have hsymm : Nat.choose n (r + 1) = Nat.choose n r := by
      have : n - r = r + 1 := by omega
      rw [← this, Nat.choose_symm (by omega)]
    rw [hunion, hsymm, ← Finset.sum_range_succ, hn2r, sum_lower_choose_odd_n r]
    have hpred : Nat.pred (2 * r + 1) = 2 * r := rfl
    rw [hpred]

/-! ### Exact binomial tail bound `C_{r - u} / C_r ≤ exp(-u^2 / n)` -/

theorem choose_step_ratio (n k : ℕ) (_hk : k + 1 ≤ n) :
    (Nat.choose n k : ℝ) * ((n - k : ℕ) : ℝ) = (Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
  exact_mod_cast (Nat.choose_succ_right_eq n k).symm

theorem binomial_tail_exp (n u : ℕ) (hn : 2 ≤ n) (hu : u ≤ n / 2) :
    (Cbin n (n / 2 - u) : ℝ) / (Cbin n (n / 2) : ℝ) ≤ Real.exp (-((u : ℝ) ^ 2) / (n : ℝ)) := by
  unfold Cbin
  induction u with
  | zero =>
    have hpos : (0 : ℝ) < (Nat.choose n (n / 2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
    simp [div_self (ne_of_gt hpos)]
  | succ k ih =>
    have hk : k ≤ n / 2 := Nat.le_of_succ_le hu
    have ih' := ih hk
    set r := n / 2
    have hstep_pos : (0 : ℝ) < (Nat.choose n (r - k) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r - k ≤ n)
    have hcr_pos : (0 : ℝ) < (Nat.choose n r : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r ≤ n)
    have hden_pos : (0 : ℝ) < ((n - (r - (k + 1)) : ℕ) : ℝ) := by
      have : 0 < n - (r - (k + 1)) := by omega
      exact_mod_cast this
    have hratio_eq :
        (Nat.choose n (r - (k + 1)) : ℝ) / (Nat.choose n (r - k) : ℝ) =
          ((r - k : ℕ) : ℝ) / ((n - (r - (k + 1)) : ℕ) : ℝ) := by
      have hsucc : r - (k + 1) + 1 = r - k := by omega
      have hch := choose_step_ratio n (r - (k + 1)) (by omega)
      rw [hsucc] at hch
      rw [div_eq_div_iff (ne_of_gt hstep_pos) (ne_of_gt hden_pos)]
      rw [mul_comm ((r - k : ℕ) : ℝ)]
      exact hch
    have hstep_bound :
        (Nat.choose n (r - (k + 1)) : ℝ) / (Nat.choose n (r - k) : ℝ) ≤
          Real.exp (-((2 * (k : ℝ) + 1) / (n : ℝ))) := by
      rw [hratio_eq]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hdiff_le : ((r - k : ℕ) : ℝ) / ((n - (r - (k + 1)) : ℕ) : ℝ) ≤
          1 - (2 * (k : ℝ) + 1) / (n : ℝ) := by
        rw [div_le_iff₀ hden_pos]
        have h1 : ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub hk]
        have h2 : ((n - (r - (k + 1)) : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) + (k : ℝ) + 1 := by
          have : n - (r - (k + 1)) = n - r + k + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : r ≤ n), Nat.cast_one]
        have h2r : (2 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by
          have : 2 * r ≤ n := by omega
          exact_mod_cast this
        have hden_le_n : (n : ℝ) - (r : ℝ) + (k : ℝ) + 1 ≤ (n : ℝ) := by
          have : n - r + k + 1 ≤ n := by omega
          have hcast : ((n - r + k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : r ≤ n), Nat.cast_one] at hcast
          exact hcast
        rw [h1, h2]
        have hmul : (2 * (k : ℝ) + 1) / (n : ℝ) * ((n : ℝ) - (r : ℝ) + (k : ℝ) + 1) ≤
            (2 * (k : ℝ) + 1) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
          nlinarith
        nlinarith
      have hexp := Real.add_one_le_exp (-((2 * (k : ℝ) + 1) / (n : ℝ)))
      linarith
    have hprod_eq :
        (Nat.choose n (r - (k + 1)) : ℝ) / (Nat.choose n r : ℝ) =
          ((Nat.choose n (r - (k + 1)) : ℝ) / (Nat.choose n (r - k) : ℝ)) *
            ((Nat.choose n (r - k) : ℝ) / (Nat.choose n r : ℝ)) := by
      field_simp [ne_of_gt hstep_pos, ne_of_gt hcr_pos]
    rw [hprod_eq]
    have hnonneg1 : (0 : ℝ) ≤ (Nat.choose n (r - (k + 1)) : ℝ) / (Nat.choose n (r - k) : ℝ) := by
      positivity
    have hnonneg2 : (0 : ℝ) ≤ Real.exp (-((k : ℝ) ^ 2) / (n : ℝ)) := Real.exp_nonneg _
    have hmul_le := mul_le_mul hstep_bound ih' (by positivity) (Real.exp_nonneg _)
    refine le_trans hmul_le ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hn_ne]
    ring_nf
    linarith

/-! ### Binary entropy `H2` and binomial mode bounds -/

/-- Binary entropy function `H₂(x) = -x log₂ x - (1 - x) log₂ (1 - x)`. -/
noncomputable def H2 (x : ℝ) : ℝ :=
  -(x * Real.logb 2 x + (1 - x) * Real.logb 2 (1 - x))

theorem choose_mul_prob_le_one (m a : ℕ) (ha : a ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Nat.choose m a : ℝ) * p ^ a * (1 - p) ^ (m - a) ≤ 1 := by
  have hsum : ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) = 1 := by
    have hbin := add_pow p (1 - p) m
    rw [add_sub_cancel, one_pow] at hbin
    calc ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)
        = ∑ k ∈ Finset.range (m + 1), p ^ k * (1 - p) ^ (m - k) * (Nat.choose m k : ℝ) :=
          Finset.sum_congr rfl (fun k _ => by ring)
      _ = 1 := hbin.symm
  refine le_trans ?_ (le_of_eq hsum)
  exact Finset.single_le_sum
    (f := fun k => (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k))
    (fun k _ => by
      have h1 : 0 ≤ 1 - p := by linarith
      positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))

theorem choose_mul_prob_mode {m k : ℕ} {p : ℝ} (_hp0 : 0 < p) (_hp1 : p < 1) :
    (∀ j ≤ m, (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j) ≤
      (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) →
    1 / ((m : ℝ) + 1) ≤ (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) := by
  intro hmax
  have hsum : ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j) = 1 := by
    have hbin := add_pow p (1 - p) m
    rw [add_sub_cancel, one_pow] at hbin
    calc ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j)
        = ∑ j ∈ Finset.range (m + 1), p ^ j * (1 - p) ^ (m - j) * (Nat.choose m j : ℝ) :=
          Finset.sum_congr rfl (fun j _ => by ring)
      _ = 1 := hbin.symm
  have hle : ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j) ≤
      ∑ _j ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) :=
    Finset.sum_le_sum (fun j hj => hmax j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hle
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hm1]
  linarith

theorem prob_mode_at_floor (m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let k := Nat.floor (((m : ℝ) + 1) * p)
    k ≤ m ∧
    ∀ j ≤ m, (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j) ≤
      (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k) := by
  intro k
  have hk_le : (k : ℝ) ≤ ((m : ℝ) + 1) * p := Nat.floor_le (by positivity)
  have hk_gt : ((m : ℝ) + 1) * p < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkm : k ≤ m := by
    have hlt : (k : ℝ) < (m : ℝ) + 1 := lt_of_le_of_lt hk_le (by nlinarith)
    have hnat : k < m + 1 := by exact_mod_cast hlt
    omega
  refine ⟨hkm, ?_⟩
  let T : ℕ → ℝ := fun j => (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j)
  have hinc : ∀ j, j < k → T j ≤ T (j + 1) := by
    intro j hjk
    have hj_le : j + 1 ≤ m := by omega
    have hch := choose_step_ratio m j hj_le
    have hpow_p : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hsub : m - j = (m - (j + 1)) + 1 := by omega
    have hpow_q : (1 - p) ^ (m - j) = (1 - p) ^ (m - (j + 1)) * (1 - p) := by
      rw [hsub, pow_succ]
    change (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j) ≤
      (Nat.choose m (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - (j + 1))
    rw [hpow_p, hpow_q]
    have hfac : ((j + 1 : ℕ) : ℝ) * (1 - p) ≤ ((m - j : ℕ) : ℝ) * p := by
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      push_cast at hj1
      rw [Nat.cast_sub (by omega : j ≤ m), Nat.cast_add, Nat.cast_one]
      nlinarith
    have hpos_j1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hnn : (0 : ℝ) ≤ p ^ j * (1 - p) ^ (m - (j + 1)) := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    have h1 : ((j + 1 : ℕ) : ℝ) * ((Nat.choose m j : ℝ) * p ^ j * ((1 - p) ^ (m - (j + 1)) * (1 - p))) ≤
        ((j + 1 : ℕ) : ℝ) * ((Nat.choose m (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (m - (j + 1))) := by
      calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose m j : ℝ) * p ^ j * ((1 - p) ^ (m - (j + 1)) * (1 - p)))
          = (Nat.choose m j : ℝ) * (((j + 1 : ℕ) : ℝ) * (1 - p)) * (p ^ j * (1 - p) ^ (m - (j + 1))) := by ring
        _ ≤ (Nat.choose m j : ℝ) * (((m - j : ℕ) : ℝ) * p) * (p ^ j * (1 - p) ^ (m - (j + 1))) := by
            gcongr
        _ = ((Nat.choose m j : ℝ) * ((m - j : ℕ) : ℝ)) * p * (p ^ j * (1 - p) ^ (m - (j + 1))) := by ring
        _ = ((Nat.choose m (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * p * (p ^ j * (1 - p) ^ (m - (j + 1))) := by rw [hch]
        _ = ((j + 1 : ℕ) : ℝ) * ((Nat.choose m (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (m - (j + 1))) := by ring
    exact le_of_mul_le_mul_left h1 hpos_j1
  have hdec : ∀ j, k ≤ j → j < m → T (j + 1) ≤ T j := by
    intro j hkj hjm
    have hj_le : j + 1 ≤ m := by omega
    have hch := choose_step_ratio m j hj_le
    have hpow_p : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hsub : m - j = (m - (j + 1)) + 1 := by omega
    have hpow_q : (1 - p) ^ (m - j) = (1 - p) ^ (m - (j + 1)) * (1 - p) := by
      rw [hsub, pow_succ]
    change (Nat.choose m (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - (j + 1)) ≤
      (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j)
    rw [hpow_p, hpow_q]
    have hfac : ((m - j : ℕ) : ℝ) * p ≤ ((j + 1 : ℕ) : ℝ) * (1 - p) := by
      have hj1 : (k : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by
        have : k + 1 ≤ j + 1 := by omega
        exact_mod_cast this
      push_cast at hj1
      rw [Nat.cast_sub (by omega : j ≤ m), Nat.cast_add, Nat.cast_one]
      nlinarith
    have hpos_j1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hnn : (0 : ℝ) ≤ p ^ j * (1 - p) ^ (m - (j + 1)) := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    have h1 : ((j + 1 : ℕ) : ℝ) * ((Nat.choose m (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (m - (j + 1))) ≤
        ((j + 1 : ℕ) : ℝ) * ((Nat.choose m j : ℝ) * p ^ j * ((1 - p) ^ (m - (j + 1)) * (1 - p))) := by
      calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose m (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (m - (j + 1)))
          = ((Nat.choose m (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * p * (p ^ j * (1 - p) ^ (m - (j + 1))) := by ring
        _ = ((Nat.choose m j : ℝ) * ((m - j : ℕ) : ℝ)) * p * (p ^ j * (1 - p) ^ (m - (j + 1))) := by rw [← hch]
        _ = (Nat.choose m j : ℝ) * (((m - j : ℕ) : ℝ) * p) * (p ^ j * (1 - p) ^ (m - (j + 1))) := by ring
        _ ≤ (Nat.choose m j : ℝ) * (((j + 1 : ℕ) : ℝ) * (1 - p)) * (p ^ j * (1 - p) ^ (m - (j + 1))) := by
            gcongr
        _ = ((j + 1 : ℕ) : ℝ) * ((Nat.choose m j : ℝ) * p ^ j * ((1 - p) ^ (m - (j + 1)) * (1 - p))) := by ring
    exact le_of_mul_le_mul_left h1 hpos_j1
  intro j hjm
  by_cases hjk : j ≤ k
  · have hup : ∀ d : ℕ, j + d ≤ k → T j ≤ T (j + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact le_trans (ih (by omega)) (hinc (j + d) (by omega))
    have hres := hup (k - j) (by omega)
    rwa [Nat.add_sub_cancel' hjk] at hres
  · have hkj : k ≤ j := by omega
    have hdown : ∀ d : ℕ, k + d ≤ m → T (k + d) ≤ T k := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact le_trans (hdec (k + d) (by omega) (by omega)) (ih (by omega))
    have hres := hdown (j - k) (by omega)
    rwa [Nat.add_sub_cancel' hkj] at hres

/-- Exact two-sided binary entropy bound `2^(m H₂(a/m)) / (m+1) ≤ choose m a ≤ 2^(m H₂(a/m))`. -/
theorem binomial_entropy_bounds (m a : ℕ) (ha0 : 0 < a) (ham : a < m) :
    (2 : ℝ) ^ ((m : ℝ) * H2 ((a : ℝ) / (m : ℝ))) / ((m : ℝ) + 1) ≤ (Nat.choose m a : ℝ) ∧
    (Nat.choose m a : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * H2 ((a : ℝ) / (m : ℝ))) := by
  let p : ℝ := (a : ℝ) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_trans ha0 ham)
  have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr ha0) hm_pos
  have hp1 : p < 1 := by
    rw [div_lt_one hm_pos]
    exact_mod_cast ham
  have h1p : 0 < 1 - p := by linarith
  have hfloor : Nat.floor (((m : ℝ) + 1) * p) = a := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · have : ((m : ℝ) + 1) * p = (a : ℝ) + p := by
        simp only [p]; field_simp [ne_of_gt hm_pos]
      linarith
    · have : ((m : ℝ) + 1) * p = (a : ℝ) + p := by
        simp only [p]; field_simp [ne_of_gt hm_pos]
      linarith
  have hmode := (prob_mode_at_floor m hp0 hp1).2
  rw [hfloor] at hmode
  have hlow := choose_mul_prob_mode hp0 hp1 hmode
  have hhigh := choose_mul_prob_le_one m a (le_of_lt ham) (le_of_lt hp0) (le_of_lt hp1)
  have hpow_eq : p ^ a * (1 - p) ^ (m - a) = (2 : ℝ) ^ (-((m : ℝ) * H2 p)) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
    have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
    have hp_eq : p = (2 : ℝ) ^ (Real.logb 2 p) := (Real.rpow_logb h2pos h2ne1 hp0).symm
    have hq_eq : 1 - p = (2 : ℝ) ^ (Real.logb 2 (1 - p)) := (Real.rpow_logb h2pos h2ne1 h1p).symm
    have h1 : p ^ a * (1 - p) ^ (m - a) =
        ((2 : ℝ) ^ (Real.logb 2 p)) ^ a * ((2 : ℝ) ^ (Real.logb 2 (1 - p))) ^ (m - a) := by
      rw [← hp_eq, ← hq_eq]
    rw [h1]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h2pos),
      ← Real.rpow_mul (le_of_lt h2pos), ← Real.rpow_add h2pos]
    congr 1
    unfold H2
    have ha_eq : (a : ℝ) = (m : ℝ) * p := by simp only [p]; field_simp [ne_of_gt hm_pos]
    have hma_eq : ((m - a : ℕ) : ℝ) = (m : ℝ) * (1 - p) := by
      rw [Nat.cast_sub (le_of_lt ham), ha_eq]; ring
    rw [ha_eq, hma_eq]
    ring
  have hinv : (2 : ℝ) ^ ((m : ℝ) * H2 p) * (p ^ a * (1 - p) ^ (m - a)) = 1 := by
    rw [hpow_eq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ ((m : ℝ) * H2 p) := Real.rpow_pos_of_pos (by norm_num) _
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlow (le_of_lt hpos_pow)
    calc (2 : ℝ) ^ ((m : ℝ) * H2 p) / ((m : ℝ) + 1)
        = (2 : ℝ) ^ ((m : ℝ) * H2 p) * (1 / ((m : ℝ) + 1)) := by ring
      _ ≤ (2 : ℝ) ^ ((m : ℝ) * H2 p) * ((Nat.choose m a : ℝ) * p ^ a * (1 - p) ^ (m - a)) := h1
      _ = (Nat.choose m a : ℝ) * ((2 : ℝ) ^ ((m : ℝ) * H2 p) * (p ^ a * (1 - p) ^ (m - a))) := by ring
      _ = (Nat.choose m a : ℝ) := by rw [hinv, mul_one]
  · have h2 := mul_le_mul_of_nonneg_left hhigh (le_of_lt hpos_pow)
    calc (Nat.choose m a : ℝ)
        = (Nat.choose m a : ℝ) * ((2 : ℝ) ^ ((m : ℝ) * H2 p) * (p ^ a * (1 - p) ^ (m - a))) := by
          rw [hinv, mul_one]
      _ = (2 : ℝ) ^ ((m : ℝ) * H2 p) * ((Nat.choose m a : ℝ) * p ^ a * (1 - p) ^ (m - a)) := by ring
      _ ≤ (2 : ℝ) ^ ((m : ℝ) * H2 p) * 1 := h2
      _ = (2 : ℝ) ^ ((m : ℝ) * H2 p) := mul_one _

/-! ### Exact rational entropy constants `E(1000) < 2^970 < 2^980`, `Q(952)`, `Q(890)` (pure kernel proof) -/

/-- Exact rational entropy constant `E(u) = u^u / (390^390 * (u - 390)^(u - 390))`. -/
def E_rat (u : ℕ) : ℚ :=
  ((u : ℚ) ^ u) / ((390 : ℚ) ^ 390 * ((u - 390 : ℕ) : ℚ) ^ (u - 390))

/-- Exact rational entropy quotient `Q(u) = E(1000)^2 / (2^1000 * E(u))`. -/
def Q_rat (u : ℕ) : ℚ :=
  (E_rat 1000) ^ 2 / ((2 : ℚ) ^ 1000 * E_rat u)

/-- Reduced tenth root of `E(1000)`: `e100 = 100^100 / (39^39 * 61^61)`. -/
def e100 : ℚ := ((100 : ℚ) ^ 100) / ((39 : ℚ) ^ 39 * (61 : ℚ) ^ 61)

/-- Reduced square root of `E(952)`: `e952h = 476^476 / (195^195 * 281^281)`. -/
def e952h : ℚ := ((476 : ℚ) ^ 476) / ((195 : ℚ) ^ 195 * (281 : ℚ) ^ 281)

/-- Reduced tenth root of `E(890)`: `e89 = 89^89 / (39^39 * 50^50)`. -/
def e89 : ℚ := ((89 : ℚ) ^ 89) / ((39 : ℚ) ^ 39 * (50 : ℚ) ^ 50)

theorem E_rat_1000_eq : E_rat 1000 = e100 ^ 10 := by
  unfold E_rat e100
  have hsub : 1000 - 390 = 610 := rfl
  rw [hsub]
  have h1 : ((1000 : ℕ) : ℚ) = 10 * 100 := by norm_num
  have h2 : (390 : ℚ) = 10 * 39 := by norm_num
  have h3 : ((610 : ℕ) : ℚ) = 10 * 61 := by norm_num
  rw [h1, h2, h3, mul_pow, mul_pow, mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have h10 : (10 : ℚ) ^ 390 * (10 : ℚ) ^ 610 = (10 : ℚ) ^ 1000 := by rw [← pow_add]
  have hne : (10 : ℚ) ^ 1000 ≠ 0 := by positivity
  calc (10 : ℚ) ^ 1000 * (100 : ℚ) ^ 1000 / ((10 : ℚ) ^ 390 * (39 : ℚ) ^ 390 * ((10 : ℚ) ^ 610 * (61 : ℚ) ^ 610))
      = (10 : ℚ) ^ 1000 * (100 : ℚ) ^ 1000 / (((10 : ℚ) ^ 390 * (10 : ℚ) ^ 610) * ((39 : ℚ) ^ 390 * (61 : ℚ) ^ 610)) := by
          rw [mul_mul_mul_comm]
    _ = (10 : ℚ) ^ 1000 * (100 : ℚ) ^ 1000 / ((10 : ℚ) ^ 1000 * ((39 : ℚ) ^ 390 * (61 : ℚ) ^ 610)) := by rw [h10]
    _ = (100 : ℚ) ^ (100 * 10) / ((39 : ℚ) ^ (39 * 10) * (61 : ℚ) ^ (61 * 10)) := by
        rw [mul_div_mul_left _ _ hne]

theorem E_rat_952_eq : E_rat 952 = e952h ^ 2 := by
  unfold E_rat e952h
  have hsub : 952 - 390 = 562 := rfl
  rw [hsub]
  have h1 : ((952 : ℕ) : ℚ) = 2 * 476 := by norm_num
  have h2 : (390 : ℚ) = 2 * 195 := by norm_num
  have h3 : ((562 : ℕ) : ℚ) = 2 * 281 := by norm_num
  rw [h1, h2, h3, mul_pow, mul_pow, mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have h2pow : (2 : ℚ) ^ 390 * (2 : ℚ) ^ 562 = (2 : ℚ) ^ 952 := by rw [← pow_add]
  have hne : (2 : ℚ) ^ 952 ≠ 0 := by positivity
  calc (2 : ℚ) ^ 952 * (476 : ℚ) ^ 952 / ((2 : ℚ) ^ 390 * (195 : ℚ) ^ 390 * ((2 : ℚ) ^ 562 * (281 : ℚ) ^ 562))
      = (2 : ℚ) ^ 952 * (476 : ℚ) ^ 952 / (((2 : ℚ) ^ 390 * (2 : ℚ) ^ 562) * ((195 : ℚ) ^ 390 * (281 : ℚ) ^ 562)) := by
          rw [mul_mul_mul_comm]
    _ = (2 : ℚ) ^ 952 * (476 : ℚ) ^ 952 / ((2 : ℚ) ^ 952 * ((195 : ℚ) ^ 390 * (281 : ℚ) ^ 562)) := by rw [h2pow]
    _ = (476 : ℚ) ^ (476 * 2) / ((195 : ℚ) ^ (195 * 2) * (281 : ℚ) ^ (281 * 2)) := by
        rw [mul_div_mul_left _ _ hne]

theorem E_rat_890_eq : E_rat 890 = e89 ^ 10 := by
  unfold E_rat e89
  have hsub : 890 - 390 = 500 := rfl
  rw [hsub]
  have h1 : ((890 : ℕ) : ℚ) = 10 * 89 := by norm_num
  have h2 : (390 : ℚ) = 10 * 39 := by norm_num
  have h3 : ((500 : ℕ) : ℚ) = 10 * 50 := by norm_num
  rw [h1, h2, h3, mul_pow, mul_pow, mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have h10 : (10 : ℚ) ^ 390 * (10 : ℚ) ^ 500 = (10 : ℚ) ^ 890 := by rw [← pow_add]
  have hne : (10 : ℚ) ^ 890 ≠ 0 := by positivity
  calc (10 : ℚ) ^ 890 * (89 : ℚ) ^ 890 / ((10 : ℚ) ^ 390 * (39 : ℚ) ^ 390 * ((10 : ℚ) ^ 500 * (50 : ℚ) ^ 500))
      = (10 : ℚ) ^ 890 * (89 : ℚ) ^ 890 / (((10 : ℚ) ^ 390 * (10 : ℚ) ^ 500) * ((39 : ℚ) ^ 390 * (50 : ℚ) ^ 500)) := by
          rw [mul_mul_mul_comm]
    _ = (10 : ℚ) ^ 890 * (89 : ℚ) ^ 890 / ((10 : ℚ) ^ 890 * ((39 : ℚ) ^ 390 * (50 : ℚ) ^ 500)) := by rw [h10]
    _ = (89 : ℚ) ^ (89 * 10) / ((39 : ℚ) ^ (39 * 10) * (50 : ℚ) ^ (50 * 10)) := by
        rw [mul_div_mul_left _ _ hne]

theorem e100_pos : 0 < e100 := by unfold e100; positivity
theorem e952h_pos : 0 < e952h := by unfold e952h; positivity
theorem e89_pos : 0 < e89 := by unfold e89; positivity

/-- 18-bit dyadic bracket for `e100` (exact integer check via `norm_num`). -/
theorem e100_bracket :
    ((365612 : ℚ) / (2 : ℚ) ^ 18) * (2 : ℚ) ^ 96 < e100 ∧
    e100 < ((365613 : ℚ) / (2 : ℚ) ^ 18) * (2 : ℚ) ^ 96 := by
  unfold e100
  constructor <;> norm_num

/-- 18-bit dyadic bracket for `e952h` (all evaluated exponents `≤ 232`, pure `norm_num`). -/
theorem e952h_bracket :
    ((434816 : ℚ) / (2 : ℚ) ^ 18) * (2 : ℚ) ^ 464 < e952h ∧
    e952h < ((434817 : ℚ) / (2 : ℚ) ^ 18) * (2 : ℚ) ^ 464 := by
  unfold e952h
  have h476 : (476 : ℚ) ^ 476 = ((476 : ℚ) ^ 119) ^ 4 := by rw [← pow_mul]
  have h281 : (281 : ℚ) ^ 281 = (281 : ℚ) ^ 140 * (281 : ℚ) ^ 141 := by rw [← pow_add]
  have h464 : (2 : ℚ) ^ 464 = ((2 : ℚ) ^ 232) ^ 2 := by rw [← pow_mul]
  rw [h476, h281, h464]
  constructor <;> norm_num

theorem E_rat_1000_lt_970 : E_rat 1000 < (2 : ℚ) ^ 970 := by
  rw [E_rat_1000_eq]
  have h1 : e100 < (2 : ℚ) ^ 97 := by
    have hb := e100_bracket.2
    have hc : ((365613 : ℚ) / (2 : ℚ) ^ 18) * (2 : ℚ) ^ 96 < (2 : ℚ) ^ 97 := by norm_num
    exact lt_trans hb hc
  calc e100 ^ 10 < ((2 : ℚ) ^ 97) ^ 10 := pow_lt_pow_left₀ h1 (le_of_lt e100_pos) (by norm_num)
    _ = (2 : ℚ) ^ 970 := by rw [← pow_mul]

theorem E_rat_1000_lt_980 : E_rat 1000 < (2 : ℚ) ^ 980 :=
  lt_trans E_rat_1000_lt_970 (pow_lt_pow_right₀ (by norm_num) (by norm_num))

theorem Q_rat_952_bounds :
    (2 : ℚ) ^ 100 < (Q_rat 952) ^ 1000 ∧ (Q_rat 952) ^ 1000 < (2 : ℚ) ^ 140 := by
  let qh : ℚ := e100 ^ 10 / ((2 : ℚ) ^ 500 * e952h)
  have hQ_eq : Q_rat 952 = qh ^ 2 := by
    unfold Q_rat
    rw [E_rat_1000_eq, E_rat_952_eq]
    simp only [qh, div_pow, mul_pow, ← pow_mul]
  have hlo1 := e100_bracket.1
  have hhi1 := e100_bracket.2
  have hlo2 := e952h_bracket.1
  have hhi2 := e952h_bracket.2
  have hqh_pos : 0 < qh := by simp only [qh]; have := e100_pos; have := e952h_pos; positivity
  have hcancel : ∀ (a b : ℚ), b ≠ 0 →
      (a * (2 : ℚ) ^ 96) ^ 10 / ((2 : ℚ) ^ 500 * (b * (2 : ℚ) ^ 464)) = a ^ 10 / (16 * b) := by
    intro a b _hb
    rw [mul_pow, ← pow_mul]
    have h2 : (2 : ℚ) ^ 500 * (b * (2 : ℚ) ^ 464) = (2 : ℚ) ^ (96 * 10) * (16 * b) := by
      have h964 : (2 : ℚ) ^ 500 * (2 : ℚ) ^ 464 = (2 : ℚ) ^ 960 * 16 := by
        rw [← pow_add, show (16 : ℚ) = (2 : ℚ) ^ 4 by norm_num, ← pow_add]
      calc (2 : ℚ) ^ 500 * (b * (2 : ℚ) ^ 464)
          = ((2 : ℚ) ^ 500 * (2 : ℚ) ^ 464) * b := by rw [mul_comm b, ← mul_assoc]
        _ = ((2 : ℚ) ^ 960 * 16) * b := by rw [h964]
        _ = (2 : ℚ) ^ (96 * 10) * (16 * b) := by rw [mul_assoc]
    rw [h2, mul_comm (a ^ 10), mul_div_mul_left _ _ (by positivity : (2 : ℚ) ^ (96 * 10) ≠ 0)]
  have hqh_lo : (26 : ℚ) / 25 < qh := by
    have hnum : (((365612 : ℚ) / (2 : ℚ) ^ 18) * (2 : ℚ) ^ 96) ^ 10 < e100 ^ 10 :=
      pow_lt_pow_left₀ hlo1 (by positivity) (by norm_num)
    have hden : (2 : ℚ) ^ 500 * e952h < (2 : ℚ) ^ 500 * (((434817 : ℚ) / (2 : ℚ) ^ 18) * (2 : ℚ) ^ 464) :=
      mul_lt_mul_of_pos_left hhi2 (by positivity)
    have hq_step :
        (((365612 : ℚ) / (2 : ℚ) ^ 18) * (2 : ℚ) ^ 96) ^ 10 /
          ((2 : ℚ) ^ 500 * (((434817 : ℚ) / (2 : ℚ) ^ 18) * (2 : ℚ) ^ 464)) < qh := by
      simp only [qh]
      rw [div_lt_div_iff₀ (by positivity) (by have := e952h_pos; positivity)]
      exact mul_lt_mul'' hnum hden (by positivity) (by have := e952h_pos; positivity)
    rw [hcancel _ _ (by positivity)] at hq_step
    have hchk : (26 : ℚ) / 25 < ((365612 : ℚ) / (2 : ℚ) ^ 18) ^ 10 / (16 * ((434817 : ℚ) / (2 : ℚ) ^ 18)) := by
      norm_num
    exact lt_trans hchk hq_step
  have hqh_hi : qh < (85 : ℚ) / 81 := by
    have hnum : e100 ^ 10 < (((365613 : ℚ) / (2 : ℚ) ^ 18) * (2 : ℚ) ^ 96) ^ 10 :=
      pow_lt_pow_left₀ hhi1 (le_of_lt e100_pos) (by norm_num)
    have hden : (2 : ℚ) ^ 500 * (((434816 : ℚ) / (2 : ℚ) ^ 18) * (2 : ℚ) ^ 464) < (2 : ℚ) ^ 500 * e952h :=
      mul_lt_mul_of_pos_left hlo2 (by positivity)
    have hq_step : qh <
        (((365613 : ℚ) / (2 : ℚ) ^ 18) * (2 : ℚ) ^ 96) ^ 10 /
          ((2 : ℚ) ^ 500 * (((434816 : ℚ) / (2 : ℚ) ^ 18) * (2 : ℚ) ^ 464)) := by
      simp only [qh]
      rw [div_lt_div_iff₀ (by have := e952h_pos; positivity) (by positivity)]
      exact mul_lt_mul'' hnum hden (by have := e100_pos; positivity) (by positivity)
    rw [hcancel _ _ (by positivity)] at hq_step
    have hchk : ((365613 : ℚ) / (2 : ℚ) ^ 18) ^ 10 / (16 * ((434816 : ℚ) / (2 : ℚ) ^ 18)) < (85 : ℚ) / 81 := by
      norm_num
    exact lt_trans hq_step hchk
  rw [hQ_eq, ← pow_mul]
  constructor
  · have h20 : (2 : ℚ) < ((26 : ℚ) / 25) ^ 20 := by norm_num
    have hlt20 : (2 : ℚ) < qh ^ 20 := lt_trans h20 (pow_lt_pow_left₀ hqh_lo (by positivity) (by norm_num))
    calc (2 : ℚ) ^ 100 < (qh ^ 20) ^ 100 := pow_lt_pow_left₀ hlt20 (by positivity) (by norm_num)
      _ = qh ^ (2 * 1000) := by rw [← pow_mul]
  · have h100 : ((85 : ℚ) / 81) ^ 100 < (2 : ℚ) ^ 7 := by norm_num
    have hlt100 : qh ^ 100 < (2 : ℚ) ^ 7 :=
      lt_trans (pow_lt_pow_left₀ hqh_hi (le_of_lt hqh_pos) (by norm_num)) h100
    calc qh ^ (2 * 1000) = (qh ^ 100) ^ 20 := by rw [← pow_mul]
      _ < ((2 : ℚ) ^ 7) ^ 20 := pow_lt_pow_left₀ hlt100 (by positivity) (by norm_num)
      _ = (2 : ℚ) ^ 140 := by rw [← pow_mul]

theorem Q_rat_890_bounds :
    (2 : ℚ) ^ 494 < (Q_rat 890) ^ 10 ∧ (Q_rat 890) ^ 10 < (2 : ℚ) ^ 495 := by
  let q89 : ℚ := e100 ^ 2 / ((2 : ℚ) ^ 100 * e89)
  have hQ_eq : Q_rat 890 = q89 ^ 10 := by
    unfold Q_rat
    rw [E_rat_1000_eq, E_rat_890_eq]
    simp only [q89, div_pow, mul_pow, ← pow_mul]
  have hq89_pos : 0 < q89 := by simp only [q89]; have := e100_pos; have := e89_pos; positivity
  have hq89_lo : (307 : ℚ) / 10 < q89 := by
    simp only [q89, e100, e89]
    norm_num
  have hq89_hi : q89 < (309 : ℚ) / 10 := by
    simp only [q89, e100, e89]
    norm_num
  rw [hQ_eq, ← pow_mul]
  constructor
  · have hlo50 : (2 : ℚ) ^ 247 < ((307 : ℚ) / 10) ^ 50 := by norm_num
    have hlo100 : (2 : ℚ) ^ 494 < ((307 : ℚ) / 10) ^ 100 := by
      calc (2 : ℚ) ^ 494 = ((2 : ℚ) ^ 247) ^ 2 := by rw [← pow_mul]
        _ < (((307 : ℚ) / 10) ^ 50) ^ 2 := pow_lt_pow_left₀ hlo50 (by positivity) (by norm_num)
        _ = ((307 : ℚ) / 10) ^ 100 := by rw [← pow_mul]
    exact lt_trans hlo100 (pow_lt_pow_left₀ hq89_lo (by positivity) (by norm_num))
  · have hhi100 : ((309 : ℚ) / 10) ^ 100 < (2 : ℚ) ^ 495 := by
      have hsq : (((309 : ℚ) / 10) ^ 50) ^ 2 < 2 * ((2 : ℚ) ^ 247) ^ 2 := by norm_num
      have h495 : (2 : ℚ) ^ 495 = 2 * ((2 : ℚ) ^ 247) ^ 2 := by
        rw [← pow_mul, show (2 : ℚ) * (2 : ℚ) ^ (247 * 2) = (2 : ℚ) ^ 1 * (2 : ℚ) ^ 494 by rw [pow_one],
          ← pow_add]
      rw [h495]
      rw [← pow_mul] at hsq
      exact hsq
    exact lt_trans (pow_lt_pow_left₀ hq89_hi (le_of_lt hq89_pos) (by norm_num)) hhi100

end PermExit1P3C

end
