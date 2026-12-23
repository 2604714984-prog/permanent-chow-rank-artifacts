import PPassageGrowth
import PermExit1P3.Core

/-! Passage through both quotients, for an arbitrary scalar predecessor
set. No decomposition, matching of coefficients, or cover is needed
to prove this estimate on an individual nonzero summand. -/
noncomputable section
namespace Paper1.Passage
open PermExit1 Module Finset PermExit1P3 Perm86.Merge
open PermExit1.RootSide
open Perm86.P2 (Test2 window density power)
universe u v
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v}
    (W : WWindowBounds n) (L : ι → Parent K n) (n2 : 2 ≤ n) (E : Finset ι)
    (i : ι) (nz : ∀ t, L i t ≠ 0)

/-- Both endpoints and all sources are tested. -/
def TinyImages (P : Parent K n) : Prop :=
  ∀ j (hj : j ≤ n), (∃ a, j = endW n a) ∨ (∃ k : Fin (count n), j = degree n k) →
    density (Phi P j hj) ≤ 1 / (n : ℝ)^12

include W n2 nz in
theorem tiny_of_test (hn : Perm86.P2.Ground.start.{u} ≤ n)
    (ht : Test2 (L i)) : TinyImages (L i) := by
  have w : window n (degree n (last W)) := by
    unfold window
    linarith [(bounds W (last W)).2.2.2.1]
  have ha := (Perm86.P2.Ground.application hn
    (scalarInput W (L i) n2 nz (bounds W (last W)).2.1 w ⊥)).1 ht
  intro j hj h
  have hw : window n j := by
    unfold window
    rcases h with ⟨a,rfl⟩ | ⟨k,rfl⟩
    · have l : (n : ℝ) ≤ 2 * (endW n a : ℝ) + 1 := by
        exact_mod_cast (show n ≤ 2 * endW n a + 1 by have := end_bounds n a; omega)
      have u : 2 * (endW n a : ℝ) ≤ n + 2 := by
        exact_mod_cast (show 2 * endW n a ≤ n + 2 by have := end_bounds n a; omega)
      rw [abs_le]
      constructor <;> linarith [show 0 ≤ power n 3 4 by unfold power; positivity]
    · linarith [(bounds W k).2.2.2.1]
  have sm := ha j hw
  have e : (Perm86.P2.Ground.bridge K n).phi (L i) j = Phi (L i) j hj := dite_eq_left hj
  rw [e, zpow_neg, zpow_ofNat, ← one_div] at sm
  exact sm

include W nz in
theorem tiny_height (ht : TinyImages (L i)) : 1 / 2 ≤ potential L n2 E i := by
  apply smallImages W.n3 (position W L n2 E i nz) (H (L i))
    (fun t => g L n2 E i (degree n t)) rfl
  constructor
  · have sm := ht (n / 2) (Nat.div_le_self n 2) (.inl ⟨false, rfl⟩)
    exact le_trans (div_le_div_of_nonneg_right
      (by unfold Perm86.P2.dim; exact_mod_cast (widthBoundH (L i) n2 _ (Nat.div_le_self n 2)).1) (by positivity)) sm
  · intro t
    have hj := (bounds W t).2.1
    have hj' : degree n t ≤ n := by omega
    have hv : v L n2 E i (degree n t) ≤ 1 / (n : ℝ)^12 := by
      rw [v, dite_eq_left hj']
      apply le_trans _ (ht _ hj' (.inr ⟨t,rfl⟩))
      have h : F4_0.vInc L n2 E i _ hj' ≤ finrank K (Phi (L i) _ hj') :=
        (Submodule.finrank_le (Vij (ordinary L n2) E i _ hj')).trans
          (widthBoundH (L i) n2 _ hj').1
      exact div_le_div_of_nonneg_right (by unfold Perm86.P2.dim; exact_mod_cast h) (by positivity)
    unfold g
    linarith [(b_unit L n2 E i _ hj).1]

include nz in
theorem passage_at (hn : Perm86.P2.Ground.start.{u} ≤ n) :
    0 ≤ potential L n2 E i ∧
    Gamma W L n2 E i ≤ (36 * (n : ℝ)^2 + 11) * potential L n2 E i ∧
    (36 * (n : ℝ)^2 + 11) * potential L n2 E i ≤ 100 * (n : ℝ)^2 * potential L n2 E i := by
  let x := position W L n2 E i nz
  have r : 0 ≤ x.P ∧ x.B + x.M + x.A ≤ (36 * (n : ℝ)^2 + 11) * x.P := by
    obtain ⟨hB,hb,hm,ha⟩ := x.bounds
    by_cases tiny : TinyImages (L i)
    · have small : 1 / 2 ≤ x.P := tiny_height W L n2 E i nz tiny
      have g := gammaCap n2 hb hm ha (Or.inl small)
      exact ⟨by linarith, g.1.trans g.2⟩
    have fail : ¬Test2 (L i) := fun h => tiny (tiny_of_test W L n2 i nz hn h)
    have step := physical_step W L n2 E i nz hn fail
    rcases le_or_gt (threshold n) x.B with bigB|sm
    · have pay : ((bands W).count : ℝ) * (big.{u} * Real.log n / n) ≤ x.B / 2 := by
        have md : ((bands W).count : ℝ) ≤ PermExit1P3C.uRad n := by
          exact_mod_cast (arrowCount (bands W) n2).1
        have big_nn : 0 ≤ big.{u} := actualPlan.{u}.hC_big
        have log_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        refine (mul_le_mul_of_nonneg_right md (by positivity)).trans ?_
        rw [← mul_div_assoc, ← mul_assoc]
        exact (headPrice hn).trans (div_le_div_of_nonneg_right bigB (by norm_num))
      have reserve := (averageReserve _ _ _ _ _ hB x.tel
        (fun k => (step k inSide).1) (fun k => (step k outSide).1) pay).1
      have g := gammaCap n2 hb hm ha (Or.inr (by linarith : threshold n / 2 ≤ x.P))
      exact ⟨by linarith,g.1.trans g.2⟩
    · refine lastArrows x W.n3 (fun k => (step k inSide).2 sm) ?_
      intro k
      apply le_trans _ ((step k outSide).2 sm)
      have h := v_unit L n2 E i outSide (degree n k) (by have := bounds W k; omega)
      exact div_nonneg (le_min h.1 (sub_nonneg.mpr h.2)) (by positivity)
  exact ⟨r.1,r.2,mul_le_mul_of_nonneg_right
    (by nlinarith [show (3 : ℝ) ≤ n by exact_mod_cast W.n3]) r.1⟩

/-- The two original constants in (1), for every order of the parents. -/
theorem passage_in_every_order [DecidableEq ι] (hn : Paper1.Passage.start.{u} ≤ n)
    (nonzero : ∀ i, term (L i) ≠ 0) (order : IndexOrder ι) (k : Fin order.m) :
    let i := order.enum k
    let E := order.before k
    let W := (tall hn).window
    let h : 2 ≤ n := by have := W.n3; omega
    0 ≤ potential L h E i ∧
    Gamma W L h E i ≤ (36 * (n : ℝ)^2 + 11) * potential L h E i ∧
    (36 * (n : ℝ)^2 + 11) * potential L h E i ≤ 100 * (n : ℝ)^2 * potential L h E i := by
  have n3 := (tall hn).window.n3
  exact passage_at (tall hn).window L (by omega) (order.before k) (order.enum k)
    ((nonzeroProduct _).mp (nonzero _)) (large hn)

end Paper1.Passage
