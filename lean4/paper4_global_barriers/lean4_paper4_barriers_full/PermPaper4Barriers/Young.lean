module
public import PermPaper4Barriers.BandFourier
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Paper 4 §3, common determinant twist. Box coordinates and row numbers are zero based. -/
namespace PermPaper4Barriers.Young

open Finset

@[expose] public noncomputable section

def length (b : YoungDiagram) := b.colLen 0

def boxes (b : YoungDiagram) := b.cells.card

theorem length_le (b : YoungDiagram) : length b ≤ boxes b := by
  unfold length boxes
  rw [b.colLen_eq_card]
  exact card_le_card (filter_subset _ _)

theorem box_row_lt {b : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ b.cells) :
    c.1 < length b :=
  lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hc) (b.colLen_anti 0 c.2 (Nat.zero_le _))

theorem row_sum (b : YoungDiagram) :
    ∑ i ∈ range (length b), (b.rowLen i : ℝ) = boxes b := by
  have H := sum_fiberwise_of_maps_to
    (s := b.cells) (t := range (length b)) (g := Prod.fst)
    (fun _ hi => mem_range.mpr (box_row_lt hi)) (fun _ => (1 : ℝ))
  simpa [YoungDiagram.rowLen_eq_card, YoungDiagram.row, boxes] using H

def hook (b : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  b.rowLen c.1 - c.2 - 1 + (b.colLen c.2 - c.1 - 1) + 1

def schur (u : ℕ) (b : YoungDiagram) : ℝ :=
  ∏ c ∈ b.cells, ((u : ℝ) + c.2 - c.1) / (hook b c : ℝ)

def gap (u : ℕ) (c : ℕ × ℕ) : ℝ :=
  (u : ℝ) - c.1 - c.2 - 1

def defect (u : ℕ) (b d : YoungDiagram) (c : ℕ × ℕ) : ℝ :=
  (b.rowLen c.1 : ℝ) * d.rowLen c.2 /
    ((gap u c + b.rowLen c.1) * (gap u c + d.rowLen c.2))

def rows (b d : YoungDiagram) := range (length b) ×ˢ range (length d)

def mixed (u : ℕ) (b d : YoungDiagram) : ℝ :=
  ∏ c ∈ rows b d, (1 - defect u b d c)

/-- The hook-content and mixed-factor expression for the Weyl dimension in (weylmixed). -/
def D (u : ℕ) (b d : YoungDiagram) : ℝ := schur u b * schur u d * mixed u b d

def floorContent (u h : ℕ) : ℝ := (u : ℝ) + 1 - h

def correction (u h : ℕ) : ℝ := 1 - (h : ℝ)^2 / (4 * floorContent u h ^ 2)

def ceiling (u n h : ℕ) : ℝ :=
  (1 + (n : ℝ) / floorContent u h)^h / correction u h

theorem floorContent_pos {u h : ℕ} (hh : h ≤ u) : 0 < floorContent u h := by
  unfold floorContent
  linarith [show (h : ℝ) ≤ u by exact_mod_cast hh]

theorem correction_pos {u h : ℕ} (hu : h ≤ u) (hh : (h : ℝ) < 2 * floorContent u h) :
    0 < correction u h := by
  have ht := floorContent_pos hu
  apply sub_pos.mpr
  rw [div_lt_one (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 2 * floorContent u h + h by positivity)]

theorem content_lb {b : YoungDiagram} {c : ℕ × ℕ} {u h : ℕ} (hb : boxes b ≤ h)
    (hc : c ∈ b.cells) : floorContent u h ≤ (u : ℝ) + c.2 - c.1 := by
  have hi : c.1 + 1 ≤ h := ((box_row_lt hc).trans_le ((length_le b).trans hb))
  unfold floorContent
  linarith [show (c.1 : ℝ) + 1 ≤ h by exact_mod_cast hi, Nat.cast_nonneg (α := ℝ) c.2]

theorem schur_pos {u : ℕ} {b : YoungDiagram} (hb : boxes b ≤ u) : 0 < schur u b := by
  apply prod_pos
  intro c hc
  exact div_pos ((floorContent_pos hb).trans_le (content_lb (le_refl _) hc))
    (by unfold hook; positivity)

theorem schur_growth {u h : ℕ} (n : ℕ) {b : YoungDiagram} (hb : boxes b ≤ h)
    (hu : h ≤ u) :
    schur (u + n) b ≤ (1 + (n : ℝ) / floorContent u h)^(boxes b) * schur u b := by
  have ht := floorContent_pos hu
  unfold boxes schur
  rw [← prod_const, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro c hc
    exact (div_pos ((floorContent_pos (hu.trans (Nat.le_add_right u n))).trans_le
      (content_lb hb hc)) (by unfold hook; positivity)).le
  intro c hc
  rw [← mul_div_assoc, Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h₁ : (n : ℝ) ≤ n / floorContent u h * ((u : ℝ) + c.2 - c.1) :=
    calc
      _ = (n : ℝ) / floorContent u h * floorContent u h := (div_mul_cancel₀ _ ht.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (content_lb hb hc) (by positivity)
  linarith

theorem gap_lb {u h : ℕ} {b d : YoungDiagram} {c : ℕ × ℕ}
    (hb : boxes b + boxes d ≤ h) (hc : c ∈ rows b d) : floorContent u h ≤ gap u c := by
  obtain ⟨hi, hj⟩ := mem_product.mp hc
  have hm : c.1 + c.2 + 2 ≤ h := by
    have hi' := (mem_range.mp hi).trans_le (length_le b)
    have hj' := (mem_range.mp hj).trans_le (length_le d)
    omega
  unfold floorContent gap
  linarith [show (c.1 : ℝ) + c.2 + 2 ≤ h by exact_mod_cast hm]

theorem defect_bounds {u h : ℕ} {b d : YoungDiagram} {c : ℕ × ℕ}
    (hb : boxes b + boxes d ≤ h) (hu : h ≤ u) (hc : c ∈ rows b d) :
    0 ≤ defect u b d c ∧ defect u b d c < 1 ∧
    defect u b d c ≤ (b.rowLen c.1 : ℝ) * d.rowLen c.2 / floorContent u h ^ 2 := by
  have ht := floorContent_pos hu
  have hg : floorContent u h ≤ gap u c := gap_lb hb hc
  have hg' := ht.trans_le hg
  unfold defect
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]
    nlinarith [mul_nonneg hg'.le (Nat.cast_nonneg (α := ℝ) (b.rowLen c.1)),
      mul_nonneg hg'.le (Nat.cast_nonneg (α := ℝ) (d.rowLen c.2))]
  · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [sq]
    exact mul_le_mul (hg.trans (le_add_of_nonneg_right (by positivity)))
      (hg.trans (le_add_of_nonneg_right (by positivity))) ht.le (by positivity)

theorem prod_estimate {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i < 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' := hf a (mem_insert_self _ _)
    have hs := fun i (hi : i ∈ s) => hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, prod_insert ha]
    have hn := sum_nonneg fun i hi => (hs i hi).1
    have hm := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr ha'.2.le)
    nlinarith [mul_nonneg ha'.1 hn]

theorem mixed_bounds {u h : ℕ} {b d : YoungDiagram}
    (hb : boxes b + boxes d ≤ h) (hu : h ≤ u) :
    correction u h ≤ mixed u b d ∧ mixed u b d ≤ 1 := by
  have ht := floorContent_pos hu
  have h₁ := fun c (hc : c ∈ rows b d) => defect_bounds hb hu hc
  constructor
  · refine le_trans ?_ (prod_estimate (rows b d) (defect u b d)
      (fun c hc => ⟨(h₁ c hc).1, (h₁ c hc).2.1⟩))
    apply sub_le_sub_left
    refine (sum_le_sum fun c hc => (h₁ c hc).2.2).trans ?_
    simp only [div_eq_mul_inv]
    rw [← sum_mul, rows, sum_product, ← sum_mul_sum _ _ (fun i => (b.rowLen i : ℝ))
      (fun j => (d.rowLen j : ℝ)), row_sum, row_sum,
      ← div_eq_mul_inv, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (boxes b : ℝ) + boxes d ≤ h := by exact_mod_cast hb
    have hh' := pow_le_pow_left₀ (by positivity) hh 2
    have hh'' : (boxes b : ℝ) * boxes d * 4 ≤ (h : ℝ)^2 := by
      nlinarith [sq_nonneg ((boxes b : ℝ) - boxes d)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh'' (by positivity)
  · exact prod_le_one₀ (fun c hc => sub_nonneg.mpr (h₁ c hc).2.1.le)
      (fun c hc => sub_le_self _ (h₁ c hc).1)

theorem D_pos {u : ℕ} {b d : YoungDiagram} (hb : boxes b + boxes d ≤ u) :
    0 < D u b d := by
  refine mul_pos (mul_pos (schur_pos (by omega)) (schur_pos (by omega))) ?_
  apply prod_pos
  exact fun c hc => sub_pos.mpr (defect_bounds hb (le_refl _) hc).2.1

theorem D_growth {u h : ℕ} (n : ℕ) {b d : YoungDiagram} (hb : boxes b + boxes d ≤ h)
    (hu : h ≤ u) (hh : (h : ℝ) < 2 * floorContent u h) :
    D (u + n) b d ≤ ceiling u n h * D u b d := by
  have ht := floorContent_pos hu
  have hc := correction_pos hu hh
  have hu' := hu.trans (Nat.le_add_right u n)
  have hb' : boxes b ≤ h := by omega
  have hd' : boxes d ≤ h := by omega
  let q := 1 + (n : ℝ) / floorContent u h
  have hq : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  have hB := schur_pos (hb'.trans hu)
  have hD := schur_pos (hd'.trans hu)
  have hB' := schur_pos (hb'.trans hu')
  have hD' := schur_pos (hd'.trans hu')
  calc
    D (u + n) b d ≤ schur (u + n) b * schur (u + n) d :=
      mul_le_of_le_one_right (mul_pos hB' hD').le (mixed_bounds hb hu').2
    _ ≤ q^(boxes b) * schur u b * (q^(boxes d) * schur u d) :=
      mul_le_mul (schur_growth n hb' hu) (schur_growth n hd' hu) hD'.le
        (hB'.le.trans (schur_growth n hb' hu))
    _ = q^(boxes b + boxes d) * (schur u b * schur u d) := by rw [pow_add]; ring
    _ ≤ q^h * (schur u b * schur u d) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hb) (mul_pos hB hD).le
    _ = ceiling u n h * (schur u b * schur u d * correction u h) := by
      change q^h * _ = q^h / correction u h * _
      field_simp
    _ ≤ ceiling u n h * D u b d := by
      apply mul_le_mul_of_nonneg_left
      · exact mul_le_mul_of_nonneg_left (mixed_bounds hb hu).1 (mul_pos hB hD).le
      · unfold ceiling
        positivity

/-- The mixed Weyl dimension ratio, uniformly for all pairs under a common budget. -/
theorem weyl_ratio {u h : ℕ} (n : ℕ) {b d : YoungDiagram} (hb : boxes b + boxes d ≤ h)
    (hu : h ≤ u) (hh : (h : ℝ) < 2 * floorContent u h) :
    D (u + n) b d / D u b d ≤
      (1 + (n : ℝ) / floorContent u h)^h /
        (1 - (h : ℝ)^2 / (4 * floorContent u h^2)) :=
  (div_le_iff₀ (D_pos (hb.trans hu))).mpr (D_growth n hb hu hh)

def slots (n : ℕ) : ℕ := n^2 - n

def growth (n : ℕ) : ℝ := (2 : ℝ)^(1 + (n : ℝ)/512)

theorem slots_add (n : ℕ) : slots n + n = n^2 := by
  unfold slots
  exact Nat.sub_add_cancel (by nlinarith)

theorem quadratic_content {h n : ℕ} (hn : 128 ≤ n) (hh : h ≤ n^2 / 1024) :
    h ≤ slots n ∧ (99/100 : ℝ) * (n : ℝ)^2 < floorContent (slots n) h ∧
    (h : ℝ) < floorContent (slots n) h := by
  have h₀ : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hh' : 1024 * (h : ℝ) ≤ (n : ℝ)^2 := by
    exact_mod_cast (show 1024 * h ≤ n^2 by omega)
  have hs : (slots n : ℝ) + n = (n : ℝ)^2 := by exact_mod_cast slots_add n
  have hsq : 128 * (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  unfold floorContent
  refine ⟨?_, by linarith, by linarith⟩
  exact_mod_cast (show (h : ℝ) ≤ slots n by linarith)

theorem length_gate {h n : ℕ} {b d : YoungDiagram} (hn : 128 ≤ n)
    (hh : h ≤ n^2 / 1024) (hb : boxes b + boxes d ≤ h) :
    length b + length d ≤ slots n :=
  (Nat.add_le_add (length_le b) (length_le d)).trans (hb.trans (quadratic_content hn hh).1)

theorem quadratic_ceiling {h n : ℕ} (hn : 128 ≤ n) (hh : h ≤ n^2 / 1024) :
    ceiling (slots n) n h ≤ growth n := by
  obtain ⟨hu, hv, hh'⟩ := quadratic_content hn hh
  have ht := floorContent_pos hu
  have hc : 1 / 2 ≤ correction (slots n) h := by
    unfold correction
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    nlinarith [sq_lt_sq' (by linarith : -floorContent (slots n) h < (h : ℝ)) hh']
  have he : (h : ℝ) * ((n : ℝ) / floorContent (slots n) h) ≤ Real.log 2 * (n / 512 : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ ht]
    have hh₀ : 1024 * (h : ℝ) ≤ (n : ℝ)^2 := by
      exact_mod_cast (show 1024 * h ≤ n^2 by omega)
    have hscale : (h : ℝ) ≤ (Real.log 2 / 512) * floorContent (slots n) h := by
      linarith [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le ht.le]
    linarith [mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg (α := ℝ) n)]
  calc
    _ ≤ Real.exp ((n : ℝ) / floorContent (slots n) h)^h / (1/2) := by
      apply div_le_div₀ (by positivity) _ (by norm_num) hc
      apply pow_le_pow_left₀ (by positivity)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = 2 * Real.exp ((h : ℝ) * ((n : ℝ) / floorContent (slots n) h)) := by
      rw [Real.exp_nat_mul]
      ring
    _ ≤ 2 * Real.exp (Real.log 2 * (n / 512 : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)
    _ = _ := by
      unfold growth
      rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one, Real.rpow_def_of_pos (by norm_num)]

theorem quadratic_ratio {h n : ℕ} {b d : YoungDiagram} (hn : 128 ≤ n)
    (hh : h ≤ n^2 / 1024) (hb : boxes b + boxes d ≤ h) :
    D (n^2) b d / D (slots n) b d ≤ (2 : ℝ)^(1 + (n : ℝ)/512) := by
  obtain ⟨hu, _, hh'⟩ := quadratic_content hn hh
  rw [← slots_add n]
  exact (weyl_ratio n hb hu (by linarith [floorContent_pos hu])).trans
    (quadratic_ceiling hn hh)

/-- One group after a *common* twist, with its multiplicity rank. -/
structure Group where
  k : ℕ
  b : YoungDiagram
  d : YoungDiagram
  multRank : ℕ

def term (n u : ℕ) (p : Group) : ℝ :=
  (n.choose p.k : ℝ) * D u p.b p.d * p.multRank

def singleSum {ι : Type*} (n u : ℕ) (s : Finset ι) (p : ι → Group) : ℝ :=
  ∑ i ∈ s, term n u (p i)

def permSum {ι : Type*} (n : ℕ) (s : Finset ι) (p : ι → Group) : ℝ :=
  ∑ i ∈ s, (n.choose (p i).k : ℝ) * term n (n^2) (p i)

def budget {ι : Type*} (s : Finset ι) (p : ι → Group) (h : ℕ) : Prop :=
  ∀ i ∈ s, boxes (p i).b + boxes (p i).d ≤ h

theorem term_nonneg {n u : ℕ} {p : Group} (hb : boxes p.b + boxes p.d ≤ u) :
    0 ≤ term n u p := by
  have := D_pos hb
  unfold term
  positivity

theorem term_growth {n h : ℕ} {p : Group} (hb : boxes p.b + boxes p.d ≤ h)
    (hu : h ≤ slots n) (hh : (h : ℝ) < 2 * floorContent (slots n) h) :
    term n (n^2) p ≤ ceiling (slots n) n h * term n (slots n) p := by
  rw [← slots_add n]
  unfold term
  calc
    _ ≤ n.choose p.k * (ceiling (slots n) n h * D (slots n) p.b p.d) * p.multRank :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (D_growth n hb hu hh) (by positivity)) (by positivity)
    _ = _ := by ring

theorem singleSum_growth {ι : Type*} {s : Finset ι} {p : ι → Group} {n h : ℕ}
    (hb : budget s p h) (hu : h ≤ slots n) (hh : (h : ℝ) < 2 * floorContent (slots n) h) :
    singleSum n (n^2) s p ≤ ceiling (slots n) n h * singleSum n (slots n) s p := by
  unfold singleSum
  rw [mul_sum]
  exact sum_le_sum (fun i hi => term_growth (hb i hi) hu hh)

theorem permSum_growth {ι : Type*} {s : Finset ι} {p : ι → Group} {n h : ℕ}
    (hb : budget s p h) (hu : h ≤ slots n) (hh : (h : ℝ) < 2 * floorContent (slots n) h) :
    permSum n s p ≤ (n.choose (n/2) : ℝ) * ceiling (slots n) n h *
      singleSum n (slots n) s p := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (singleSum_growth hb hu hh) (by positivity))
  unfold permSum singleSum
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_middle (p i).k n)
  apply term_nonneg
  rw [← slots_add n]
  exact ((hb i hi).trans hu).trans (Nat.le_add_right ..)

/-- The quotient implication of (younggroup), given its two representation-theoretic estimates. -/
theorem grouped_weyl_ratio {ι : Type*} {s : Finset ι} {p : ι → Group} {n h : ℕ} {r d : ℝ}
    (hb : budget s p h) (hu : h ≤ slots n) (hh : (h : ℝ) < 2 * floorContent (slots n) h)
    (hr : 0 < r) (hl : singleSum n (slots n) s p ≤ r) (hd : d ≤ permSum n s p) :
    d / r ≤ (n.choose (n/2) : ℝ) * ceiling (slots n) n h := by
  apply (div_le_iff₀ hr).mpr
  refine (hd.trans (permSum_growth hb hu hh)).trans (mul_le_mul_of_nonneg_left hl ?_)
  have := correction_pos hu hh
  have := floorContent_pos hu
  unfold ceiling
  positivity

theorem quadratic_sums {ι : Type*} {s : Finset ι} {p : ι → Group} {n h : ℕ}
    (hn : 128 ≤ n) (hh : h ≤ n^2 / 1024) (hb : budget s p h) :
    singleSum n (n^2) s p ≤ growth n * singleSum n (slots n) s p := by
  obtain ⟨hu, _, hh'⟩ := quadratic_content hn hh
  exact (singleSum_growth hb hu (by linarith [floorContent_pos hu])).trans
    (mul_le_mul_of_nonneg_right (quadratic_ceiling hn hh)
      (sum_nonneg fun i hi => term_nonneg ((hb i hi).trans hu)))

/-- A dimension comparison for any retained diagram, before taking the maximum
in the Schur--Weyl trace estimate. -/
theorem schur_restriction {n u t : ℕ} {b : YoungDiagram} (hb : boxes b = t)
    (ht : t ≤ n) (hu : t < u) :
    schur n b / schur u b ≤ (((n : ℝ) + t) / (u - (t : ℝ)))^t := by
  have hy := hb.le.trans hu.le
  have hp : 0 < (u : ℝ) - t := sub_pos.mpr (by exact_mod_cast hu)
  rw [div_le_iff₀ (schur_pos hy), ← hb, boxes, ← prod_const]
  unfold schur
  rw [← prod_mul_distrib]
  apply prod_le_prod₀
  · intro c hc
    exact (div_pos ((floorContent_pos ht).trans_le (content_lb hb.le hc))
      (by unfold hook; positivity)).le
  intro c hc
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hr : b.rowLen c.1 ≤ boxes b := by
    rw [b.rowLen_eq_card]
    exact card_le_card (filter_subset _ _)
  have hj : c.2 ≤ boxes b := (YoungDiagram.mem_iff_lt_rowLen.mp hc).le.trans hr
  have hl : (u : ℝ) - boxes b ≤ (u : ℝ) + c.2 - c.1 := by
    apply le_trans _ (content_lb (le_refl _) hc)
    unfold floorContent
    linarith
  rw [hb] at hj hl
  rw [show b.cells.card = t from hb]
  calc
    _ ≤ (n : ℝ) + t := by
      linarith [show (c.2 : ℝ) ≤ t by exact_mod_cast hj, Nat.cast_nonneg (α := ℝ) c.1]
    _ = ((n : ℝ) + t) / (u - (t : ℝ)) * (u - (t : ℝ)) :=
      (div_mul_cancel₀ _ hp.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem choose_bound {m t : ℕ} : (m.choose t : ℝ) ≤ (3 / (t : ℝ) * m)^t := by
  rcases le_or_gt t m with h | h
  · apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp 1 / (t : ℝ) * m)
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right Real.exp_one_lt_three.le (by positivity)) (by positivity)) t)
    exact (single_le_sum (f := fun i => (m.choose i : ℝ)) (fun _ _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_self t))).trans (Real.sum_choose_le_exp_pow h)
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero]
    positivity

def cut (n : ℕ) := n / 6

theorem cut_bounds {n : ℕ} (hn : 128 ≤ n) :
    21 ≤ cut n ∧ 6 * cut n ≤ n ∧ n ≤ 7 * cut n := by
  unfold cut
  omega

theorem concentration_ratio {n u : ℕ} (hn : 128 ≤ n) (hu : slots n ≤ u) :
    ((n : ℝ) + cut n) / (u - (cut n : ℝ)) ≤ 6 / (5 * (n : ℝ)) := by
  have h₁ : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₂ : 6 * (cut n : ℝ) ≤ n := by exact_mod_cast (cut_bounds hn).2.1
  have h₃ : (n : ℝ)^2 ≤ (u : ℝ) + n := by
    exact_mod_cast ((slots_add n).symm.le.trans (Nat.add_le_add_right hu n))
  have hn' : 128 * (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  have hu' : 0 < (u : ℝ) - cut n := by linarith
  rw [div_le_div_iff₀ hu' (by linarith)]
  nlinarith

theorem tail_bound {n u m : ℕ} (hn : 128 ≤ n) (hu : slots n ≤ u)
    (hm : m ≤ n^2 / 1024) :
    (m.choose (cut n) : ℝ) * (((n : ℝ) + cut n) / (u - (cut n : ℝ)))^(cut n)
      ≤ (1 / 40 : ℝ)^(cut n) := by
  have h₁ : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₂ : 0 < (cut n : ℝ) := by exact_mod_cast (show 0 < cut n by
    have := cut_bounds hn; omega)
  have h₃ : (n : ℝ) ≤ 7 * cut n := by exact_mod_cast (cut_bounds hn).2.2
  have h₄ : (1024 : ℝ) * m ≤ (n : ℝ)^2 := by
    exact_mod_cast (show 1024 * m ≤ n^2 by omega)
  have h₅ : cut n < slots n := by
    have := cut_bounds hn
    have := slots_add n
    nlinarith
  have hn' : 0 < (n : ℝ) := by linarith
  have hu' : 0 < (u : ℝ) - cut n := sub_pos.mpr (by exact_mod_cast h₅.trans_le hu)
  calc
    _ ≤ (3 / (cut n : ℝ) * m)^(cut n) * (6 / (5 * (n : ℝ)))^(cut n) :=
      mul_le_mul choose_bound
        (pow_le_pow_left₀ (by positivity) (concentration_ratio hn hu) _) (by positivity)
        (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      field_simp
      nlinarith

theorem concentration_per_shape {n u m : ℕ} {b : YoungDiagram} (hn : 128 ≤ n)
    (hu : slots n ≤ u) (hm : m ≤ n^2 / 1024) (hb : boxes b = cut n) :
    (m.choose (cut n) : ℝ) * (schur n b / schur u b) ≤ (1 / 40 : ℝ)^(cut n) := by
  have hj := cut_bounds hn
  have hk : cut n < slots n := by
    have := slots_add n
    nlinarith
  exact (mul_le_mul_of_nonneg_left (schur_restriction hb (by omega) (hk.trans_le hu))
    (by positivity)).trans (tail_bound hn hu hm)

theorem specializations {n : ℕ} (hn : 128 ≤ n) :
    ((n + cut n - 2).choose (cut n) : ℝ) ≤ (24 : ℝ)^(cut n) := by
  have h := cut_bounds hn
  have h₂ : 0 < (cut n : ℝ) := by exact_mod_cast (show 0 < cut n by omega)
  refine choose_bound.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  rw [div_mul_eq_mul_div, div_le_iff₀ h₂]
  exact_mod_cast (show 3 * (n + cut n - 2) ≤ 24 * cut n by omega)

section Shear

open Module LinearMap

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

/-- Common kernel of all specializations of a family of linear maps. -/
def common {Y : Type*} (A : Y → E →ₗ[K] F) : Submodule K E := ⨅ y, ker (A y)

variable [FiniteDimensional K E]

theorem restrict_loss (W : Submodule K E) (f : E →ₗ[K] F) :
    finrank K W ≤ finrank K (W ⊓ ker f : Submodule K E) + finrank K (LinearMap.range f) := by
  have h := W.finrank_sup_add_finrank_inf_eq (ker f)
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := (W ⊔ ker f : Submodule K E).finrank_le
  omega

theorem finite_loss {Y : Type*} (A : Y → E →ₗ[K] F) (s : Finset Y) {r : ℝ}
    (h : ∀ y, (finrank K (LinearMap.range (A y)) : ℝ) ≤ r) :
    (finrank K E : ℝ) ≤ finrank K (⨅ y ∈ s, ker (A y) : Submodule K E) + s.card * r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have htop : (⨅ y ∈ (∅ : Finset Y), ker (A y)) = ⊤ := by
      refine top_unique (le_iInf fun y => le_iInf fun hy => ?_)
      simp at hy
    rw [htop]
    simp
  | @insert y s hy ih =>
    rw [card_insert_of_notMem hy, Nat.cast_add, Nat.cast_one, Finset.iInf_insert, inf_comm]
    have h₁ := restrict_loss (⨅ z ∈ s, ker (A z) : Submodule K E) (A y)
    have h₂ := Nat.cast_le (α := ℝ) |>.mpr h₁
    rw [Nat.cast_add] at h₂
    linarith [h y]

variable [FiniteDimensional K F]

theorem specialization_loss {Y I : Type*} [Fintype I] (A : Y → E →ₗ[K] F)
    (C : I → E →ₗ[K] F) {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ y, A y ∈ Submodule.span K (Set.range C))
    (h : ∀ y, (finrank K (LinearMap.range (A y)) : ℝ) ≤ r) :
    (finrank K E : ℝ) ≤ finrank K (common A) + Fintype.card I * r := by
  classical
  obtain ⟨Z, a, _, he, hi⟩ := exists_linearIndependent' K A
  have : Finite Z := hi.finite
  let _ : Fintype Z := Fintype.ofFinite Z
  have hc : Fintype.card Z ≤ Fintype.card I := by
    rw [← finrank_span_eq_card hi, he]
    have hm : Submodule.span K (Set.range A) ≤ Submodule.span K (Set.range C) :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hA)
    exact (Submodule.finrank_mono hm).trans (finrank_range_le_card C)
  have hk : (⨅ z ∈ (univ : Finset Z), ker ((A ∘ a) z) : Submodule K E) ≤ common A := by
    simp only [mem_univ, iInf_pos]
    intro x hx
    have hx' : Submodule.span K (Set.range (A ∘ a)) ≤
        ker (applyₗ (R := K) (M₂ := F) x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z, rfl⟩
      exact (Submodule.mem_iInf _).mp hx z
    rw [he] at hx'
    apply (Submodule.mem_iInf _).mpr
    exact fun y => hx' (Submodule.subset_span (Set.mem_range_self y))
  refine (finite_loss (A ∘ a) univ (fun z => h (a z))).trans ?_
  rw [card_univ]
  exact add_le_add (by exact_mod_cast Submodule.finrank_mono hk)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hr)

/-- An arbitrary degree-`t` homogeneous polynomial family in `j` shear coordinates. -/
def family {j t : ℕ} (C : Sym (Fin j) t → E →ₗ[K] F) (y : Fin j → K) : E →ₗ[K] F :=
  ∑ w, ((Sym.map y w : Multiset K).prod) • C w

theorem shear_loss {n : ℕ} (hn : 128 ≤ n)
    (C : Sym (Fin (n-1)) (cut n) → E →ₗ[K] F)
    (h : ∀ y, (finrank K (LinearMap.range (family C y)) : ℝ) ≤
      2 * (1 / 40 : ℝ)^(cut n) * finrank K E) :
    (3/4 : ℝ) * finrank K E ≤ finrank K (common (family C)) := by
  have hs : ∀ y, family C y ∈ Submodule.span K (Set.range C) := by
    intro y
    exact Submodule.sum_mem _ (fun w _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self w)))
  have h₁ := specialization_loss (family C) C (by positivity) hs h
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, show n-1 + cut n -1 = n + cut n - 2 by omega] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (specializations hn)
    (show 0 ≤ 2 * (1 / 40 : ℝ)^(cut n) * finrank K E by positivity)
  have h₃ : (24 : ℝ)^(cut n) * (1 / 40 : ℝ)^(cut n) ≤ 1/8 := by
    rw [← mul_pow]
    exact (pow_le_pow_of_le_one (by norm_num : 0 ≤ (24:ℝ) * (1/40))
      (by norm_num) (cut_bounds hn).1).trans (by norm_num)
  linarith [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) (finrank K E))]

end Shear

section Signed

open Band Module MvPolynomial

variable {n : ℕ} {K : Type} [Field K] {E V W : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {α : Type*}

theorem cut_characters (hn : 128 ≤ n) :
    2^(cut n - 1) ≤ Fintype.card (Short n (cut n + 1)) := by
  have ht := cut_bounds hn
  rw [short_card n _ (by omega), loss, ← Nat.sum_range_choose]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (show cut n - 1 + 1 ≤ n by omega)) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  split_ifs
  · exact Nat.choose_le_choose _ (by omega)
  · omega

/-- Character packets in the direct sum of the single-product images.
All images are identified with one vector space E by transport. -/
def packet (f : V →ₗ[K] E) (n : ℕ) :
    (Short n (cut n + 1) → V) →ₗ[K] (Sign n → E) where
  toFun x s := ∑ t, chi K t.val s • f (x t)
  map_add' := by
    intro x y
    ext s
    simp [smul_add, sum_add_distrib]
  map_smul' := by
    intro c x
    ext s
    simp [smul_sum, smul_comm c]

theorem extract (f : V →ₗ[K] E) (x : Short n (cut n + 1) → V)
    (t : Short n (cut n + 1)) :
    ∑ s, chi K t.val s • packet f n x s = (2:K)^(n-1) • f (x t) := by
  simp only [packet, LinearMap.coe_mk, AddHom.coe_mk, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, chi_orth]
  rw [sum_eq_single t]
  · simp
  · intro u _ h
    simp [show t.val ≠ u.val from fun e => h (Subtype.ext e.symm)]
  · simp

theorem packet_inj [CharZero K] {f : V →ₗ[K] E} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (packet f n) := by
  intro x y h
  funext t
  apply hf
  have ht := extract f x t
  rw [h, extract] at ht
  exact (smul_right_injective E (pow_ne_zero _ (by norm_num : (2:K) ≠ 0)) ht).symm

def signed (B : Sign n → E →ₗ[K] (α → K)) : (Sign n → E) →ₗ[K] (α → K) where
  toFun x := ∑ s, chi K univ s • B s (x s)
  map_add' := by
    intro x y
    simp [smul_add, sum_add_distrib]
  map_smul' := by
    intro c x
    simp [smul_sum, smul_comm c]

/-- The surviving shear trajectories are polynomial on the sign cube. -/
def lowDegree (f : V →ₗ[K] E) (B : Sign n → E →ₗ[K] (α → K)) : Prop :=
  ∀ (x : V) (i : α), ∃ p : MvPolynomial (Fin (n-1)) K,
    p.totalDegree + cut n + 1 ≤ n ∧ ∀ s, B s (f x) i = eval (bit K s) p

theorem packet_kernel {f : V →ₗ[K] E} {B : Sign n → E →ₗ[K] (α → K)}
    (h : lowDegree f B) :
    LinearMap.range (packet f n) ≤ LinearMap.ker (signed B) := by
  rintro _ ⟨x, rfl⟩
  apply LinearMap.mem_ker.mpr
  funext i
  simp only [signed, packet, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, Pi.zero_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro t _
  obtain ⟨p, hp, he⟩ := h (x t) i
  have ht : (charPoly K t.val * p).totalDegree + 2 ≤ n := by
    have := totalDegree_mul (charPoly K t.val) p
    have := charPoly_degree K t.val
    have := t.property
    omega
  simpa only [he, map_mul, eval_charPoly] using low_zero _ ht

/-- The rank loss from actual signed operator images and low-degree trajectories. -/
theorem signed_loss [CharZero K] [FiniteDimensional K V] [FiniteDimensional K E]
    {f : V →ₗ[K] E} {B : Sign n → E →ₗ[K] (α → K)}
    (hn : 128 ≤ n) (hf : Function.Injective f) (h : lowDegree f B)
    (J : W →ₗ[K] (Sign n → E)) :
    finrank K (LinearMap.range ((signed B).comp J)) + 2^(cut n - 1) * finrank K V ≤
      2^(n-1) * finrank K E := by
  have hk := Submodule.finrank_mono (packet_kernel h)
  rw [LinearMap.finrank_range_of_inj (packet_inj hf n), finrank_pi_fintype] at hk
  simp only [sum_const, card_univ, smul_eq_mul] at hk
  have hJ := Submodule.finrank_mono (LinearMap.range_comp_le_range J (signed B))
  have hr := (signed B).finrank_range_add_finrank_ker
  rw [finrank_pi_fintype K (M := fun _ : Sign n => E)] at hr
  simp only [sum_const, card_univ, smul_eq_mul, Sign, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hr
  exact (Nat.add_le_add hJ ((Nat.mul_le_mul_right _ (cut_characters hn)).trans hk)).trans hr.le

end Signed

theorem growth_pos (n : ℕ) : 0 < growth n := by
  unfold growth
  positivity

theorem short_loss_factor {n : ℕ} (hn : 128 ≤ n) :
    2 * (1 / 40 : ℝ)^(cut n) * growth n ≤ 1 / 8 := by
  have h := cut_bounds hn
  have h₁ : 1 + (n : ℝ)/512 ≤ cut n := by
    linarith [show (n : ℝ) ≤ 7 * cut n by exact_mod_cast h.2.2,
      show 21 ≤ (cut n : ℝ) by exact_mod_cast h.1]
  have h₂ : growth n ≤ 2^(cut n) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h₁
  refine (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ 2 * (1 / 40 : ℝ)^(cut n))).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (by norm_num : (0:ℝ) ≤ 1/40 * 2) (by norm_num) h.1)
    (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

theorem exponential_deficit {n : ℕ} (hn : 128 ≤ n) :
    (2 : ℝ)^((n : ℝ)/10) * (4 * growth n) ≤ (2 : ℝ)^(cut n - 1) := by
  have h := cut_bounds hn
  have h₁ : (n : ℝ) + 1 ≤ 6 * cut n + 6 := by
    exact_mod_cast (show n + 1 ≤ 6 * cut n + 6 by unfold cut; omega)
  have h₂ : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₃ : ((cut n - 1 : ℕ) : ℝ) + 1 = cut n := by
    exact_mod_cast (show cut n - 1 + 1 = cut n by omega)
  have h₄ : (4 : ℝ) = (2:ℝ)^(2:ℝ) := by norm_num
  unfold growth
  rw [h₄, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

theorem degree_allowance {n d : ℕ} (hn : 128 ≤ n)
    (hd : d ≤ n - ((n+1)/2 - cut n) + cut n - 1) : d + cut n + 1 ≤ n := by
  unfold cut at *
  omega

/-- A convex trace decomposition into retained Schur types. The rank estimate
from that decomposition still has to be supplied by representation theory. -/
theorem trace_tail {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (b : ι → YoungDiagram) {n u m : ℕ} (hn : 128 ≤ n) (hu : slots n ≤ u)
    (hm : m ≤ n^2 / 1024) (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∑ i ∈ s, w i ≤ 1)
    (hb : ∀ i ∈ s, boxes (b i) = cut n) :
    (m.choose (cut n) : ℝ) * ∑ i ∈ s, w i * (schur n (b i) / schur u (b i)) ≤
      (1/40 : ℝ)^(cut n) := by
  refine le_trans ?_ (mul_le_of_le_one_left
    (by positivity : (0:ℝ) ≤ (1/40 : ℝ)^(cut n)) ht)
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (concentration_per_shape hn hu hm (hb i hi)) (hw i hi)

section Rank

open Band Module LinearMap

variable {n h : ℕ} {K : Type} [Field K]
  {E F V W G : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup G] [Module K G]
  {ι α : Type*} {s : Finset ι} {p : ι → Group}
  [FiniteDimensional K V] [FiniteDimensional K F] [FiniteDimensional K E]

def survivors (n : ℕ) (C : Sym (Fin (n-1)) (cut n) → V →ₗ[K] F) (S : V →ₗ[K] G) :
    Submodule K V := common (family C) ⊓ ker S

theorem surviving_dimension (hn : 128 ≤ n) (hh : h ≤ n^2 / 1024)
    (hb : budget s p h) (C : Sym (Fin (n-1)) (cut n) → V →ₗ[K] F) (S : V →ₗ[K] G)
    (hV : singleSum n (slots n) s p ≤ 2 * finrank K V)
    (hC : ∀ y, (finrank K (LinearMap.range (family C y)) : ℝ) ≤
      2 * (1 / 40 : ℝ)^(cut n) * finrank K V)
    (hS : (finrank K (LinearMap.range S) : ℝ) ≤
      2 * (1 / 40 : ℝ)^(cut n) * singleSum n (n^2) s p) :
    singleSum n (slots n) s p ≤ 4 * finrank K (survivors n C S) := by
  have hU := shear_loss hn C hC
  have h₁ : (finrank K (common (family C)) : ℝ) ≤
      finrank K (survivors n C S) + (finrank K (LinearMap.range S) : ℝ) := by
    unfold survivors
    exact_mod_cast restrict_loss (common (family C)) S
  have h₂ : (finrank K (LinearMap.range S) : ℝ) ≤ 1/8 * singleSum n (slots n) s p := by
    refine (hS.trans (mul_le_mul_of_nonneg_left (quadratic_sums hn hh hb)
      (by positivity))).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (short_loss_factor hn) ?_
    exact sum_nonneg fun i hi => term_nonneg ((hb i hi).trans (quadratic_content hn hh).1)
  linarith

/-- Quantitative Young rank reduction. Here E is one product image, V the
selected large-k subspace, C the coefficients of the simultaneous t-slot
shear tests, and S the short-cut map. The hypotheses expose the geometric
estimates required to apply this result to an equivariant operator. -/
theorem quadratic_rank_reduction [CharZero K] (hn : 128 ≤ n) (hh : h ≤ n^2 / 1024)
    (hb : budget s p h) (C : Sym (Fin (n-1)) (cut n) → V →ₗ[K] F) (S : V →ₗ[K] G)
    (hV : singleSum n (slots n) s p ≤ 2 * finrank K V)
    (hC : ∀ y, (finrank K (LinearMap.range (family C y)) : ℝ) ≤
      2 * (1 / 40 : ℝ)^(cut n) * finrank K V)
    (hS : (finrank K (LinearMap.range S) : ℝ) ≤
      2 * (1 / 40 : ℝ)^(cut n) * singleSum n (n^2) s p)
    (hE : (finrank K E : ℝ) ≤ singleSum n (n^2) s p)
    (hR : 0 < finrank K E)
    (f : (survivors n C S) →ₗ[K] E) (hf : Function.Injective f)
    (B : Sign n → E →ₗ[K] (α → K)) (hB : lowDegree f B)
    (J : W →ₗ[K] (Sign n → E)) :
    (finrank K (LinearMap.range ((signed B).comp J)) : ℝ) / finrank K E ≤
      (2:ℝ)^(n-1) - (2:ℝ)^((n:ℝ)/10) := by
  have hU := surviving_dimension hn hh hb C S hV hC hS
  have hR' : 0 < (finrank K E : ℝ) := by exact_mod_cast hR
  have h₁ : (finrank K E : ℝ) ≤ 4 * growth n * finrank K (survivors n C S) := by
    refine ((hE.trans (quadratic_sums hn hh hb)).trans
      (mul_le_mul_of_nonneg_left hU (growth_pos n).le)).trans ?_
    exact le_of_eq (by ring)
  have h₂ : (2:ℝ)^((n:ℝ)/10) * finrank K E ≤
      (2:ℝ)^(cut n - 1) * finrank K (survivors n C S) := by
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (exponential_deficit hn) (by positivity)
  have h₃ := Nat.cast_le (α := ℝ) |>.mpr (signed_loss hn hf hB J)
  push_cast at h₃
  rw [div_le_iff₀ hR']
  linarith

end Rank

/-- In the bare length-gate regime, the number of boxes need not be small. -/
theorem schur_pos_of_length {u : ℕ} {b : YoungDiagram} (h : length b ≤ u) :
    0 < schur u b := by
  apply prod_pos
  intro c hc
  apply div_pos _ (by unfold hook; positivity)
  have h₁ : (c.1 : ℝ) < u := by exact_mod_cast (box_row_lt hc).trans_le h
  linarith [Nat.cast_nonneg (α := ℝ) c.2]

theorem D_pos_of_length {u : ℕ} {b d : YoungDiagram}
    (h : length b + length d ≤ u) : 0 < D u b d := by
  refine mul_pos (mul_pos (schur_pos_of_length (by omega))
    (schur_pos_of_length (by omega))) ?_
  apply prod_pos
  intro c hc
  obtain ⟨hi, hj⟩ := mem_product.mp hc
  have hg : 0 < gap u c := by
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have : (c.1 : ℝ) + c.2 + 1 < u := by
      exact_mod_cast (show c.1 + c.2 + 1 < u by omega)
    unfold gap
    linarith
  unfold defect
  rw [sub_pos, div_lt_one (by positivity)]
  nlinarith [mul_nonneg hg.le (Nat.cast_nonneg (α := ℝ) (b.rowLen c.1)),
    mul_nonneg hg.le (Nat.cast_nonneg (α := ℝ) (d.rowLen c.2))]

theorem quadratic_mixed {n h u : ℕ} {b d : YoungDiagram} (hn : 128 ≤ n)
    (hh : h ≤ n^2 / 1024) (hb : boxes b + boxes d ≤ h) (hu : slots n ≤ u) :
    schur u b * schur u d ≤ 2 * D u b d := by
  obtain ⟨hm, _, ht⟩ := quadratic_content hn hh
  have hv : (h : ℝ) < floorContent u h := by
    unfold floorContent at *
    linarith [show (slots n : ℝ) ≤ u by exact_mod_cast hu]
  have hp := floorContent_pos (hm.trans hu)
  have hc : 1 / 2 ≤ correction u h := by
    unfold correction
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    nlinarith [sq_lt_sq' (by linarith : -floorContent u h < (h : ℝ)) hv]
  have hs : 0 < schur u b * schur u d :=
    mul_pos (schur_pos (by omega)) (schur_pos (by omega))
  unfold D
  linarith [mul_le_mul_of_nonneg_left (hc.trans (mixed_bounds hb (hm.trans hu)).1) hs.le]

section Grouped

open Module LinearMap

variable {n : ℕ} {K ι : Type*} [Field K] [Fintype ι]
    {E F : Type*} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [FiniteDimensional K E] {p : ι → Group}
    {P X : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)]
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    [∀ i, FiniteDimensional K (P i)] [∀ i, FiniteDimensional K (X i)]

/-- Group bounds for an actual factorization through the catalytic images and an
injective restriction to the selected product blocks. The existence of these
data from the highest-weight decomposition is a separate question. -/
theorem grouped_ranks (MP MX : E →ₗ[K] F)
    (A : E →ₗ[K] ((i : ι) → P i)) (B : ((i : ι) → P i) →ₗ[K] F)
    (L : ((i : ι) → X i) →ₗ[K] E)
    (hP : ∀ i, (finrank K (P i) : ℝ) =
      (n.choose (p i).k : ℝ) * term n (n^2) (p i))
    (hX : ∀ i, (finrank K (X i) : ℝ) = term n (slots n) (p i))
    (hM : MP = B.comp A) (hL : Function.Injective (MX.comp L)) :
    singleSum n (slots n) univ p ≤ (finrank K (LinearMap.range MX) : ℝ) ∧
      (finrank K (LinearMap.range MP) : ℝ) ≤ permSum n univ p := by
  constructor
  · have h := Submodule.finrank_mono (LinearMap.range_comp_le_range L MX)
    rw [LinearMap.finrank_range_of_inj hL, finrank_pi_fintype] at h
    unfold singleSum
    simp_rw [← hX]
    exact_mod_cast h
  · have h := (Submodule.finrank_mono (LinearMap.range_comp_le_range A B)).trans
      B.finrank_range_le
    rw [finrank_pi_fintype] at h
    unfold permSum
    rw [hM]
    simp_rw [← hP]
    exact_mod_cast h

def groupRatio (n : ℕ) (p : Group) : ℝ :=
  n.choose p.k * D (n^2) p.b p.d / D (slots n) p.b p.d

/-- The maximum over active groups in (younggroup), without a small-box assumption. -/
theorem grouped_max {d r : ℝ}
    (hg : ∀ i, length (p i).b + length (p i).d ≤ slots n)
    (ha : ∃ i, 0 < (p i).multRank)
    (hr : 0 < r) (hl : singleSum n (slots n) univ p ≤ r)
    (hd : d ≤ permSum n univ p) :
    ∃ i, 0 < (p i).multRank ∧ d / r ≤ groupRatio n (p i) := by
  let s := univ.filter (fun j => 0 < (p j).multRank)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := ha
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmax⟩ := exists_max_image s (fun j => groupRatio n (p j)) hs
  have hpos : 0 ≤ groupRatio n (p i) := by
    have h₁ := D_pos_of_length (hg i)
    have h₂ := D_pos_of_length ((hg i).trans (Nat.sub_le (n^2) n))
    unfold groupRatio
    positivity
  refine ⟨i, (mem_filter.mp hi).2, (div_le_iff₀ hr).mpr (hd.trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left hl hpos)))⟩
  unfold singleSum permSum
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  by_cases h : 0 < (p j).multRank
  · have hm := hmax j (mem_filter.mpr ⟨hj, h⟩)
    have hD := D_pos_of_length (hg j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm ?_)
    · unfold term groupRatio
      exact le_of_eq (by field_simp)
    · unfold term
      positivity
  · simp [term, Nat.eq_zero_of_not_pos h]

end Grouped

def transpose (n : ℕ) (p : Group) : Group :=
  ⟨n - p.k, p.d, p.b, p.multRank⟩

theorem mixed_swap (u : ℕ) (b d : YoungDiagram) : mixed u d b = mixed u b d := by
  unfold mixed
  apply prod_bij (fun c _ => c.swap)
  · intro c hc
    exact mem_product.mpr (mem_product.mp hc).symm
  · intro x _ y _ he
    exact congrArg Prod.swap he
  · intro y hy
    exact ⟨y.swap, mem_product.mpr (mem_product.mp hy).symm, rfl⟩
  · rintro ⟨i,j⟩ _
    simp only [defect, Prod.swap, gap]
    congr 1
    ring

theorem transpose_term (p : Group) (n u : ℕ) (hk : p.k ≤ n) :
    term n u (transpose n p) = term n u p := by
  simp only [term, transpose, D, Nat.choose_symm hk, mixed_swap u p.b p.d]
  ring

theorem transpose_budget {ι : Type*} {s : Finset ι} {p : ι → Group}
    {h : ℕ} (n : ℕ) (hb : budget s p h) : budget s (transpose n ∘ p) h := by
  intro i hi
  simp only [Function.comp_apply, transpose]
  rw [add_comm]
  exact hb i hi

def heavy {ι : Type*} (n : ℕ) (s : Finset ι) (p : ι → Group) : ℝ :=
  singleSum n (slots n) (s.filter (fun i => (n+1)/2 ≤ (p i).k)) p

/-- Selecting the heavy side does not require distinct `k` values and
counts the middle layer in both orientations when n is even. -/
theorem orientation {ι : Type*} {s : Finset ι} {p : ι → Group} {n : ℕ}
    (hk : ∀ i ∈ s, (p i).k ≤ n)
    (hg : ∀ i ∈ s, length (p i).b + length (p i).d ≤ slots n) :
    singleSum n (slots n) s p ≤ 2 * heavy n s p ∨
    singleSum n (slots n) s (transpose n ∘ p) ≤ 2 * heavy n s (transpose n ∘ p) := by
  have he : singleSum n (slots n) s (transpose n ∘ p) = singleSum n (slots n) s p :=
    sum_congr rfl fun i hi => transpose_term _ _ _ (hk i hi)
  rw [he]
  have h : singleSum n (slots n) s p ≤ heavy n s p + heavy n s (transpose n ∘ p) := by
    unfold heavy singleSum
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hD := D_pos_of_length (hg i hi)
    have ht : 0 ≤ term n (slots n) (p i) := by unfold term; positivity
    simp only [Function.comp_apply, transpose_term _ _ _ (hk i hi)]
    change _ ≤ _ + if (n+1)/2 ≤ n - (p i).k then _ else _
    split_ifs <;> first | linarith | omega
  rcases le_total (heavy n s p) (heavy n s (transpose n ∘ p)) with _|_
  · right; linarith
  · left; linarith

/-- The simultaneous-slot tail bound after passing from separate Schur
factors to the mixed Cartan component. The trace estimate is explicit here,
so the remaining Schur--Weyl decomposition is not silently assumed. -/
theorem trace_to_mixed {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (ν : ι → YoungDiagram) {n u m h : ℕ} {b d : YoungDiagram} {r : ℝ}
    (hn : 128 ≤ n) (hu : slots n ≤ u) (hh : h ≤ n^2 / 1024)
    (hb : boxes b + boxes d ≤ h) (hm : m ≤ h)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∑ i ∈ s, w i ≤ 1)
    (hν : ∀ i ∈ s, boxes (ν i) = cut n)
    (hr : r ≤ (m.choose (cut n) : ℝ) *
      (∑ i ∈ s, w i * (schur n (ν i) / schur u (ν i))) * (schur u b * schur u d)) :
    r ≤ 2 * (1/40 : ℝ)^(cut n) * D u b d := by
  have hu' := (quadratic_content hn hh).1.trans hu
  have hs : 0 < schur u b * schur u d :=
    mul_pos (schur_pos (by omega)) (schur_pos (by omega))
  refine (hr.trans (mul_le_mul_of_nonneg_right
    (trace_tail s w ν hn hu (hm.trans hh) hw ht hν) hs.le)).trans ?_
  rw [mul_comm (2:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (quadratic_mixed hn hh hb hu) (by positivity)

theorem strict_deficit {n : ℕ} {q : ℝ}
    (hq : q ≤ (2:ℝ)^(n-1) - (2:ℝ)^((n:ℝ)/10)) : q < (2:ℝ)^(n-1) :=
  hq.trans_lt (sub_lt_self _ (by positivity))

end

end PermPaper4Barriers.Young

